// Hissə Radar 24/7 — server.js
// Yahoo Finance (açar tələb olunmur) ilə ABŞ hissələrini 7/24 skan edir, bal verir,
// siqnalları izləyir, Telegrama göndərir və tarixi məlumatla backtest edir.
import express from "express";
import fs from "fs";
import path from "path";
import crypto from "crypto";
import { fileURLToPath } from "url";

const __dir = path.dirname(fileURLToPath(import.meta.url));
const env = process.env;
const PORT = +env.PORT || 3000;
const DATA_DIR = env.DATA_DIR || path.join(__dir, "data");
const TG_TOKEN = env.TG_TOKEN || "";
const TG_CHAT = env.TG_CHAT || "";
const ACCESS_KEY = env.ACCESS_KEY || "";
const SELF_URL = env.RENDER_EXTERNAL_URL || env.SELF_URL || "";
const UA = "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/124.0 Safari/537.36";

const sleep = ms => new Promise(r => setTimeout(r, ms));
const log = (...a) => console.log(new Date().toISOString().slice(11, 19), ...a);
const mean = a => (a.length ? a.reduce((x, y) => x + y, 0) / a.length : 0);
const median = a => { if (!a.length) return 0; const s = [...a].sort((x, y) => x - y), m = s.length >> 1; return s.length % 2 ? s[m] : (s[m - 1] + s[m]) / 2; };
const clamp = (v, lo, hi) => Math.min(hi, Math.max(lo, v));
async function pool(items, n, fn) {
  let i = 0;
  await Promise.all(Array.from({ length: Math.min(n, items.length) }, async () => {
    while (i < items.length) { const x = items[i++]; await fn(x); }
  }));
}

/* ───────────── Universe ───────────── */
const DEFAULT_UNI = `NVDA TSLA AMD PLTR SMCI COIN MARA RIOT SOFI HOOD RIVN LCID AFRM UPST IONQ RKLB SOUN CVNA MSTR RGTI AAPL MSFT AMZN GOOGL META NFLX AVGO INTC MU QCOM ARM
SNOW CRWD NET DDOG SHOP PYPL UBER ABNB DKNG RBLX U ROKU PINS SNAP LYFT NIO XPEV LI F GM BA LMT CCL AAL UAL DAL NCLH OXY XOM CVX FCX AA NEM HIVE CLSK BITF CIFR WULF IREN APLD
OKLO SMR NNE JOBY ACHR LUNR ASTS ORCL ADBE CRM NOW PANW FTNT ZS OKTA TEAM MDB PATH AI BBAI BE PLUG FCEL RUN ENPH FSLR LAC ALB MP UEC CCJ LEU VST CEG TLN RDW PL GME AMC
BYND CHWY W ETSY CELH ELF DUOL APP TTD DASH CORZ NBIS SOUN TEM RXRX MRNA NVAX BNTX CRSP BEAM NTLA LLY NVO LSCC QUBT QBTS AEHR COHR LITE CIEN JBL DELL SNDK WDC STX TSM ASML AMAT LRCX KLAC
ANET VRT GEV PWR WMT COST HD DIS NKE SBUX MCD JPM BAC GS C WFC V MA UNH PFE JNJ MRK ABBV`.split(/\s+/).filter(Boolean);

/* ───────────── NYSE saatları ───────────── */
const HOL = new Set("2026-01-01 2026-01-19 2026-02-16 2026-04-03 2026-05-25 2026-06-19 2026-07-03 2026-09-07 2026-11-26 2026-12-25 2027-01-01 2027-01-18 2027-02-15 2027-03-26 2027-05-31 2027-06-18 2027-07-05 2027-09-06 2027-11-25 2027-12-24".split(" "));
const EARLY = new Set(["2026-11-27", "2026-12-24", "2027-11-26"]); // 13:00-da bağlanır
const OPEN_MIN = 570;
function etParts(d = new Date()) {
  const p = Object.fromEntries(new Intl.DateTimeFormat("en-US", { timeZone: "America/New_York", year: "numeric", month: "2-digit", day: "2-digit", weekday: "short", hour: "numeric", minute: "numeric", hourCycle: "h23" }).formatToParts(d).map(x => [x.type, x.value]));
  return { date: `${p.year}-${p.month}-${p.day}`, wd: p.weekday, min: (+p.hour % 24) * 60 + +p.minute };
}
/* Render-in pulsuz planı 15 dəq trafiksiz yuxuya gedir. Saatları qənaət etmək üçün default: yalnız ABŞ bazarı ətrafında oyaq saxla.
   KEEPALIVE=market (default: iş günləri ET 08:30-16:30) | always (7/24) | off */
const KEEPALIVE = (env.KEEPALIVE || "market").toLowerCase();
const closeMin = date => (EARLY.has(date) ? 780 : 960);
function marketState(d = new Date()) {
  const e = etParts(d), trading = !["Sat", "Sun"].includes(e.wd) && !HOL.has(e.date), cm = closeMin(e.date);
  return { date: e.date, trading, open: trading && e.min >= OPEN_MIN && e.min < cm, afterClose: trading && e.min >= cm + 5, frac: clamp((e.min - OPEN_MIN) / (cm - OPEN_MIN), 0.05, 1) };
}

function wantAwake(d = new Date()) {
  if (KEEPALIVE === "always") return true;
  if (KEEPALIVE === "off") return false;
  const e = etParts(d);
  return !["Sat", "Sun"].includes(e.wd) && !HOL.has(e.date) && e.min >= 510 && e.min < 990;
}
function secsToOpen(d = new Date()) { // bazar açılışına qalan saniyə (yalnız həmin gün açılışdan əvvəl)
  const e = etParts(d);
  return !["Sat", "Sun"].includes(e.wd) && !HOL.has(e.date) && e.min < OPEN_MIN ? (OPEN_MIN - e.min) * 60 : Infinity;
}

/* ───────────── Ayarlar və vəziyyət ───────────── */
const DEF = { thr: 55, minRelVol: 2, minPct: 3, maxPct: 60, minPrice: 1, minDollarVol: 500000, clean: true, tgOn: true, scanOpen: 120, scanClosed: 900, watch: [] };
let state = { settings: { ...DEF }, sent: {}, first: {}, signals: [], digestDay: "" };
let dirty = false;
const STATE_FILE = path.join(DATA_DIR, "state.json");
function loadState() {
  try {
    const j = JSON.parse(fs.readFileSync(STATE_FILE, "utf8"));
    state = { ...state, ...j, settings: { ...DEF, ...(j.settings || {}) } };
  } catch (e) { /* ilk işə salma */ }
}
function saveState() {
  if (!dirty) return;
  try {
    fs.mkdirSync(DATA_DIR, { recursive: true });
    const tmp = STATE_FILE + ".tmp";
    fs.writeFileSync(tmp, JSON.stringify(state));
    fs.renameSync(tmp, STATE_FILE);
    dirty = false;
  } catch (e) { log("state yazıla bilmədi:", e.message); }
}
const S = () => state.settings;
const mark = () => { dirty = true; };

/* ───────────── Yahoo ───────────── */
let yBlock = 0, lastErr = "";
function parseChart(res) {
  const q = res.indicators?.quote?.[0] || {}, ts = res.timestamp || [], bars = [];
  for (let i = 0; i < ts.length; i++) {
    const c = q.close?.[i];
    if (c == null || !isFinite(c)) continue;
    bars.push({ t: ts[i] * 1000, o: q.open?.[i] ?? c, h: q.high?.[i] ?? c, l: q.low?.[i] ?? c, c, v: q.volume?.[i] ?? 0 });
  }
  return { meta: res.meta || {}, bars };
}
async function yChart(sym, range) {
  const url = `https://query1.finance.yahoo.com/v8/finance/chart/${encodeURIComponent(sym)}?range=${range}&interval=1d&includePrePost=false`;
  const r = await fetch(url, { headers: { "User-Agent": UA, Accept: "application/json" }, signal: AbortSignal.timeout(15000) });
  if (r.status === 429) { yBlock = Date.now() + 60000; throw new Error("Yahoo limiti (429)"); }
  if (!r.ok) throw new Error("Yahoo HTTP " + r.status);
  const j = await r.json();
  const res = j?.chart?.result?.[0];
  if (!res) throw new Error(j?.chart?.error?.description || "məlumat yoxdur");
  return parseChart(res);
}
/* Yahoo-nun hazır "günün ən çox qalxanları" siyahısı (alınmasa sakitcə keçilir) */
let dynSyms = [], dynAt = 0;
async function discover() {
  if (Date.now() - dynAt < 600000) return;
  dynAt = Date.now();
  const out = new Set();
  for (const id of ["day_gainers", "most_actives"]) {
    try {
      const r = await fetch(`https://query1.finance.yahoo.com/v1/finance/screener/predefined/saved?formatted=false&lang=en-US&region=US&scrIds=${id}&count=40`, { headers: { "User-Agent": UA }, signal: AbortSignal.timeout(12000) });
      if (!r.ok) continue;
      const j = await r.json();
      for (const q of j?.finance?.result?.[0]?.quotes || []) if (/^[A-Z]{1,5}$/.test(q.symbol || "")) out.add(q.symbol);
    } catch (e) { /* mənbə əlçatan deyil */ }
  }
  if (out.size) dynSyms = [...out].slice(0, 60);
}
const universe = () => [...new Set([...DEFAULT_UNI, ...(env.EXTRA_SYMBOLS || "").split(/[ ,]+/).filter(Boolean), ...S().watch, ...dynSyms])];

/* ───────────── Xüsusiyyətlər və bal ───────────── */
function features(bars, i, o = {}) {
  if (i < 25) return null;
  const prev = bars[i - 1].c, price = o.price ?? bars[i].c;
  if (!(prev > 0) || !(price > 0)) return null;
  const pct = (price / prev - 1) * 100;
  const w20 = bars.slice(i - 20, i), w60 = bars.slice(Math.max(0, i - 60), i);
  const avgV = mean(w20.map(b => b.v)), vol = bars[i].v;
  const exp = avgV * (o.frac ? Math.pow(o.frac, 0.7) : 1);
  const relVol = exp > 0 ? vol / exp : 0;
  const high20 = Math.max(...w20.map(b => b.h)), high60 = Math.max(...w60.map(b => b.h));
  const cl = bars.slice(Math.max(0, i - 49), i + 1).map(b => b.c); cl[cl.length - 1] = price;
  const sma20 = mean(cl.slice(-20)), sma50 = cl.length >= 50 ? mean(cl) : null;
  let tr = 0;
  for (let k = i - 14; k < i; k++) { const b = bars[k], pc = bars[k - 1].c; tr += Math.max(b.h - b.l, Math.abs(b.h - pc), Math.abs(b.l - pc)); }
  const atrPct = (tr / 14) / prev * 100, z = atrPct > 0 ? pct / atrPct : 0;
  const c = {
    move: Math.min(35, Math.max(0, pct) * 3.5),
    vol: relVol > 1 ? Math.min(30, Math.log(relVol) * 14) : 0,
    brk: (price > high20 ? 15 : 0) + (price > high60 ? 5 : 0),
    z: Math.min(10, Math.max(0, z - 1) * 3),
    trend: (price > sma20 ? 5 : 0) + (sma50 != null && sma20 > sma50 ? 5 : 0)
  };
  const score = Math.round(Math.min(100, c.move + c.vol + c.brk + c.z + c.trend));
  return { price, pct, relVol, score, c, avgDV: avgV * price, brk: price > high60 ? 2 : price > high20 ? 1 : 0, z };
}
const stageOf = pct => (pct < 15 ? "erkən" : pct < 40 ? "güclü" : "gec");
const junkName = (sym, name) => /\b(ETF|ETN|Fund|Trust|Warrants?|Rights?|Units?)\b/i.test(name || "") || (sym.length >= 5 && /[WRU]$/.test(sym));

/* ───────────── Skan ───────────── */
const rows = new Map();
let status = { lastScan: 0, durMs: 0, ok: 0, fail: 0, size: 0, err: "", scans: 0, nextAt: 0 };

function buildRow(sym, meta, bars, ms) {
  if (bars.length < 30) return null;
  const type = meta.instrumentType;
  const name = meta.longName || meta.shortName || "";
  if (S().clean && ((type && type !== "EQUITY") || junkName(sym, name))) return null;
  const i = bars.length - 1;
  const lastDate = etParts(new Date(bars[i].t)).date;
  const fresh = ms.open && lastDate === ms.date;
  const livePx = fresh && meta.regularMarketPrice > 0 ? meta.regularMarketPrice : undefined;
  const f = features(bars, i, { price: livePx, frac: fresh ? ms.frac : 0 });
  if (!f) return null;
  return {
    s: sym, n: name.slice(0, 40), p: +f.price.toFixed(f.price < 1 ? 4 : 2), pc: +f.pct.toFixed(2), rv: +f.relVol.toFixed(2), sc: f.score,
    st: stageOf(f.pct), c: Object.fromEntries(Object.entries(f.c).map(([k, v]) => [k, +v.toFixed(1)])), br: f.brk, av: Math.round(f.avgDV),
    h: bars.slice(-30).map(b => +b.c.toFixed(4)), f: fresh, t: Date.now()
  };
}
const passes = r => {
  const s = S(), w = s.watch.includes(r.s);
  return r.f && r.sc >= (w ? s.thr - 10 : s.thr) && r.rv >= s.minRelVol && r.pc >= (w ? s.minPct / 2 : s.minPct) && r.pc <= s.maxPct && r.p >= s.minPrice && r.av >= s.minDollarVol;
};

async function scanOnce() {
  const t0 = Date.now(), ms = marketState(), syms = universe();
  let ok = 0, fail = 0;
  await discover();
  await pool(syms, 5, async s => {
    if (Date.now() < yBlock) { fail++; return; }
    try {
      const { meta, bars } = await yChart(s, "3mo");
      const row = buildRow(s, meta, bars, ms);
      if (row) rows.set(s, row); else rows.delete(s);
      ok++;
    } catch (e) { fail++; lastErr = e.message; }
  });
  for (const [s, r] of rows) if (Date.now() - r.t > 6 * 3600e3) rows.delete(s);
  status = { ...status, lastScan: Date.now(), durMs: Date.now() - t0, ok, fail, size: rows.size, scans: status.scans + 1, err: ok === 0 ? (lastErr || "Məlumat mənbəyi cavab vermir") : "" };
  await postScan(ms);
}

/* ───────────── Siqnallar, Telegram, nəticə izləmə ───────────── */
async function sendTG(text) {
  if (!TG_TOKEN || !TG_CHAT) return false;
  try {
    const r = await fetch(`https://api.telegram.org/bot${TG_TOKEN}/sendMessage`, { method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify({ chat_id: TG_CHAT, text }), signal: AbortSignal.timeout(15000) });
    const j = await r.json();
    if (!j.ok) log("Telegram xətası:", j.description);
    return !!j.ok;
  } catch (e) { log("Telegram qoşulma xətası:", e.message); return false; }
}
const bakuTime = () => new Date().toLocaleTimeString("az", { timeZone: "Asia/Baku", hour: "2-digit", minute: "2-digit" });
const why = r => [r.br === 2 ? "60 günlük zirvəni aşdı" : r.br === 1 ? "20 günlük zirvəni aşdı" : "", r.rv >= 3 ? `həcm ×${r.rv.toFixed(1)}` : ""].filter(Boolean).join(" · ");
const stageTxt = { "erkən": "erkən mərhələ", "güclü": "artıq güclü qalxıb", "gec": "çox qalxıb, gec ola bilər" };
const line = r => `${r.st === "erkən" ? "🟢" : r.st === "güclü" ? "🟠" : "🔴"} ${r.s}  +${r.pc.toFixed(1)}%  $${r.p}\n   bal ${r.sc}/100 · ${stageTxt[r.st]}${why(r) ? " · " + why(r) : ""}`;

async function postScan(ms) {
  const now = Date.now(), day = ms.date;
  for (const k in state.sent) if (!k.startsWith(day)) delete state.sent[k];
  for (const k in state.first) if (!k.startsWith(day)) delete state.first[k];

  /* 1) yeni siqnallar (yalnız bazar açıq və qiymət təzə olanda) */
  const fresh = [...rows.values()].filter(passes).sort((a, b) => b.sc - a.sc);
  for (const r of fresh) {
    if (!state.first[day + r.s]) {
      state.first[day + r.s] = now;
      state.signals.push({ id: now + r.s, s: r.s, p: r.p, t: now, sc: r.sc, st: r.st, pc: r.pc, rv: r.rv, tg: false });
      mark();
    }
  }
  state.signals = state.signals.slice(-300);

  /* 2) Telegram (göndərilməyənləri 30 dəqiqəyə qədər təkrar yoxla) */
  const queue = state.signals.filter(x => !x.tg && now - x.t < 30 * 60e3).sort((x, y) => y.sc - x.sc);
  if (S().tgOn && queue.length && TG_TOKEN && TG_CHAT) {
    const batch = queue.slice(0, 6), rs = batch.map(x => rows.get(x.s)).filter(Boolean);
    if (rs.length) {
      const ok = await sendTG("🚀 Hissə Radar — yeni siqnal\n\n" + rs.map(line).join("\n\n") + (queue.length > 6 ? `\n\n+ daha ${queue.length - 6} siqnal` : "") + `\n\n⏱ ${bakuTime()} (Bakı) · maliyyə məsləhəti deyil`);
      if (ok) { batch.forEach(x => (x.tg = true)); mark(); }
    } else { batch.forEach(x => (x.tg = true)); mark(); }
  } else if (!S().tgOn || !TG_TOKEN || !TG_CHAT) queue.forEach(x => (x.tg = true));

  /* 3) nəticə izləmə: +1 saat, +1 gün */
  for (const x of state.signals) {
    const e = now - x.t, r = rows.get(x.s);
    if (!r || !(r.p > 0)) continue;
    if (!x.h && e >= 36e5) { x.h = e < 72e5 ? r.p : -1; mark(); }
    if (!x.d && e >= 864e5) { x.d = e < 1296e5 ? r.p : -1; mark(); }
  }

  /* 4) günün yekunu (bağlanışdan sonra bir dəfə) */
  if (ms.afterClose && state.digestDay !== day && S().tgOn && TG_TOKEN && rows.size > 20) {
    const top = [...rows.values()].filter(r => r.av >= S().minDollarVol && r.p >= S().minPrice).sort((a, b) => b.pc - a.pc).slice(0, 5);
    const sigs = state.signals.filter(x => state.first[day + x.s]);
    if (await sendTG("📊 Günün yekunu\n\n" + top.map(r => `${r.s}  +${r.pc.toFixed(1)}%  $${r.p}  (həcm ×${r.rv.toFixed(1)})`).join("\n") + `\n\nBu gün ${sigs.length} siqnal verildi.`)) { state.digestDay = day; mark(); }
  } else if (ms.afterClose && state.digestDay !== day) { state.digestDay = day; mark(); }
}

/* ───────────── Backtest ───────────── */
const hist = new Map(); // sym -> {t, bars}
let btStatus = { done: 0, total: 0, running: false, at: 0 };
async function loadHistories() {
  if (btStatus.running) return;
  const syms = DEFAULT_UNI.filter((s, i, a) => a.indexOf(s) === i).filter(s => !hist.has(s) || Date.now() - hist.get(s).t > 20 * 3600e3);
  if (!syms.length) return;
  btStatus = { done: 0, total: syms.length, running: true, at: Date.now() };
  await pool(syms, 3, async s => {
    for (let a = 0; a < 2; a++) {
      if (Date.now() < yBlock) await sleep(yBlock - Date.now() + 500);
      try { const { meta, bars } = await yChart(s, "1y"); if (bars.length > 90 && (!meta.instrumentType || meta.instrumentType === "EQUITY")) hist.set(s, { t: Date.now(), bars }); break; }
      catch (e) { await sleep(800); }
    }
    btStatus.done++;
    await sleep(150);
  });
  btStatus.running = false;
  log(`backtest tarixi: ${hist.size} hissə`);
}
const statsOf = a => {
  if (!a.length) return { n: 0, win: 0, avg: 0, med: 0, best: 0, worst: 0 };
  return { n: a.length, win: +(a.filter(x => x > 0).length / a.length * 100).toFixed(1), avg: +mean(a).toFixed(2), med: +median(a).toFixed(2), best: +Math.max(...a).toFixed(1), worst: +Math.min(...a).toFixed(1) };
};
function backtest(p) {
  const H = [1, 3, 5], sig = { 1: [], 3: [], 5: [] }, base = { 1: [], 3: [], 5: [] }, samples = [];
  for (const [sym, { bars }] of hist) {
    let last = -99;
    for (let i = 60; i < bars.length - 5; i++) {
      const f = features(bars, i);
      if (!f || f.price < p.minPrice || f.avgDV < p.minDV) continue;
      const entry = bars[i + 1].o;
      if (!(entry > 0)) continue;
      const rets = H.map(k => (bars[i + k].c / entry - 1) * 100 - p.cost);
      H.forEach((k, j) => base[k].push(rets[j]));
      if (f.score >= p.score && f.relVol >= p.relvol && f.pct >= p.pct && f.pct <= p.maxpct && i - last > 5) {
        last = i;
        H.forEach((k, j) => sig[k].push(rets[j]));
        samples.push({ s: sym, d: new Date(bars[i].t).toISOString().slice(0, 10), pct: +f.pct.toFixed(1), rv: +f.relVol.toFixed(1), sc: f.score, r1: +rets[0].toFixed(1), r3: +rets[1].toFixed(1), r5: +rets[2].toFixed(1) });
      }
    }
  }
  samples.sort((a, b) => (a.d < b.d ? 1 : -1));
  return { params: p, symbols: hist.size, signal: Object.fromEntries(H.map(k => [k, statsOf(sig[k])])), baseline: Object.fromEntries(H.map(k => [k, statsOf(base[k])])), samples: samples.slice(0, 25), btStatus,
    notes: ["Siqnal gün bağlanışında müəyyən edilir, alış növbəti günün açılışında hesablanır.", "Yalnız indi siyahıda olan hissələr yoxlanır (sağ qalma təhrifi: sonradan düşüb çıxanlar yoxdur).", "Gerçək alışda genişlənmiş spred və doldurulma qiyməti nəticəni pisləşdirə bilər."] };
}

/* ───────────── HTTP ───────────── */
const app = express();
app.disable("x-powered-by");
app.use(express.json({ limit: "20kb" }));
app.use((req, res, next) => {
  res.set({ "X-Content-Type-Options": "nosniff", "X-Frame-Options": "DENY", "Referrer-Policy": "no-referrer",
    "Content-Security-Policy": "default-src 'self'; style-src 'self' 'unsafe-inline' https://fonts.googleapis.com; font-src https://fonts.gstatic.com; script-src 'self' 'unsafe-inline'; img-src 'self' data:; connect-src 'self'; frame-ancestors 'none'" });
  next();
});
const hash = s => crypto.createHash("sha256").update(String(s)).digest();
const authed = req => !ACCESS_KEY || crypto.timingSafeEqual(hash(req.get("x-key") || ""), hash(ACCESS_KEY));
const hits = new Map();
function limited(req) {
  const k = req.ip, now = Date.now(), a = (hits.get(k) || []).filter(t => now - t < 60000);
  a.push(now); hits.set(k, a);
  return a.length > 40;
}

app.get("/health", (req, res) => res.json({ ok: true, scans: status.scans, lastScan: status.lastScan }));
app.get("/", (req, res) => res.sendFile(path.join(__dir, "index.html")));

app.get("/api/state", (req, res) => {
  const ms = marketState(), all = [...rows.values()], s = S();
  const sorted = all.sort((a, b) => b.sc - a.sc || b.pc - a.pc).slice(0, 150).map(r => ({ ...r, sig: passes(r), w: s.watch.includes(r.s), fa: state.first[ms.date + r.s] || 0 }));
  const done = state.signals.filter(x => x.h > 0), doneD = state.signals.filter(x => x.d > 0);
  const rs = (arr, k) => arr.map(x => (x[k] / x.p - 1) * 100);
  const sum = (arr, k) => { const v = rs(arr, k); return { n: v.length, win: v.length ? Math.round(v.filter(x => x > 0).length / v.length * 100) : 0, avg: +mean(v).toFixed(2) }; };
  res.json({
    now: Date.now(), market: { open: ms.open, trading: ms.trading },
    status: { ...status, nextAt: status.lastScan ? status.lastScan + (ms.open ? s.scanOpen : s.scanClosed) * 1000 : 0, universe: universe().length, uptime: Math.round(process.uptime()) },
    mood: all.length ? Math.round(all.filter(r => r.pc > 0).length / all.length * 100) : 0,
    settings: s, tg: !!(TG_TOKEN && TG_CHAT), needKey: !!ACCESS_KEY,
    rows: sorted, signals: [...state.signals].reverse().slice(0, 80),
    outcomes: { h: sum(done, "h"), d: sum(doneD, "d") }, bt: { ...btStatus, have: hist.size }
  });
});
app.get("/api/backtest", (req, res) => {
  if (limited(req)) return res.status(429).json({ error: "Çox sorğu" });
  const q = req.query, n = (k, d, lo, hi) => clamp(+q[k] || (q[k] === "0" ? 0 : d), lo, hi);
  const p = { score: n("score", 55, 10, 100), relvol: n("relvol", 2, 0, 20), pct: n("pct", 3, 0, 50), maxpct: n("maxpct", 40, 5, 200), minPrice: n("minprice", 2, 0, 500), minDV: n("mindv", 500000, 0, 1e9), cost: n("cost", 0.3, 0, 5) };
  if (hist.size < 10) return res.json({ error: "Tarixi məlumat hələ yüklənir", btStatus });
  res.json(backtest(p));
});
app.post("/api/settings", (req, res) => {
  if (limited(req)) return res.status(429).json({ error: "Çox sorğu" });
  if (!authed(req)) return res.status(401).json({ error: "Giriş açarı yanlışdır" });
  const b = req.body || {}, s = S();
  const num = (k, lo, hi) => { if (b[k] !== undefined && isFinite(+b[k])) s[k] = clamp(+b[k], lo, hi); };
  num("thr", 20, 100); num("minRelVol", 0, 20); num("minPct", 0, 50); num("maxPct", 5, 500); num("minPrice", 0, 500); num("minDollarVol", 0, 1e9); num("scanOpen", 60, 900); num("scanClosed", 300, 7200);
  if (b.clean !== undefined) s.clean = !!b.clean;
  if (b.tgOn !== undefined) s.tgOn = !!b.tgOn;
  if (Array.isArray(b.watch)) s.watch = [...new Set(b.watch.map(x => String(x).toUpperCase().trim()).filter(x => /^[A-Z.\-]{1,6}$/.test(x)))].slice(0, 40);
  mark(); saveState();
  res.json({ ok: true, settings: s });
});
app.post("/api/test-telegram", async (req, res) => {
  if (limited(req)) return res.status(429).json({ error: "Çox sorğu" });
  if (!authed(req)) return res.status(401).json({ error: "Giriş açarı yanlışdır" });
  if (!TG_TOKEN || !TG_CHAT) return res.status(400).json({ error: "TG_TOKEN və TG_CHAT mühit dəyişənləri qurulmayıb" });
  res.json({ ok: await sendTG("✅ Hissə Radar 24/7 bağlantısı işləyir") });
});

/* ───────────── İşə salma ───────────── */
loadState();
const server = app.listen(PORT, () => log(`Hissə Radar 24/7 → port ${PORT}`));
let stopping = false;
async function mainLoop() {
  await sleep(500);
  while (!stopping) {
    try { await scanOnce(); if (status.scans === 1 || Date.now() - btStatus.at > (hist.size < 10 ? 600e3 : 20 * 3600e3)) loadHistories().catch(e => log("tarix xətası", e.message)); }
    catch (e) { lastErr = e.message; log("skan xətası:", e.message); }
    const ms = marketState();
    await sleep(Math.max(30, Math.min(ms.open ? S().scanOpen : S().scanClosed, secsToOpen() + 5)) * 1000);
  }
}
mainLoop();
setInterval(saveState, 30000);
if (SELF_URL) setInterval(() => { if (wantAwake()) fetch(SELF_URL + "/health", { signal: AbortSignal.timeout(15000) }).catch(e => log("self-ping alınmadı:", e.message)); }, 8 * 60e3); // Render yuxuya getməsin
const shutdown = () => { stopping = true; saveState(); server.close(() => process.exit(0)); setTimeout(() => process.exit(0), 3000); };
process.on("SIGTERM", shutdown); process.on("SIGINT", shutdown);
process.on("unhandledRejection", e => log("unhandledRejection:", e?.message || e));
export { features, backtest, wantAwake, secsToOpen }; // test üçün
