// loanr liquidation keeper (mainnet). Runs forever; every scan is logged to keeper.log.
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { L, web3, spl, assess, plan, buildIxs, decodePrice, POS_SEED, SYM, toNum } from "./core.mjs";
const { Connection, PublicKey, Keypair, Transaction } = web3;

const HERE = path.dirname(fileURLToPath(import.meta.url));
const DIR = process.env.KEEPER_DIR || HERE;            // where keeper.log and liquidations.txt are written
const LOG = process.env.KEEPER_LOG || path.join(DIR, "keeper.log");
const KEYPAIR = process.env.KEEPER_KEYPAIR || path.join(HERE, "keeper.json");
const SCAN_MS = Number(process.env.SCAN_MS || 12_000);
const PROGRAM = new PublicKey("3r1UhB9X1UptGmX7vbVLw4MovTGEixGwfT8aqSqxuRbo");
const MARKET = new PublicKey("BQtWMg3yi3JGe9LdVVZ6WbA6AY6B6GHkPKxpZ1V9YVSH");
const USDC_MINT = L.USDC_MINT.mainnet;
const FEEDS = [L.SPONSORED_FEED[0], L.SPONSORED_FEED[1]];
const DEFAULT_RPCS = ["https://solana-rpc.publicnode.com", "https://solana.publicnode.com", "https://solana.api.pocket.network", "https://api.mainnet-beta.solana.com"];
const RPCS = (process.env.RPC_URLS || "").split(",").map((s) => s.trim()).filter(Boolean);
if (!RPCS.length) RPCS.push(...DEFAULT_RPCS);
const SOL_RESERVE = 15_000_000n; // keep 0.015 SOL for fees and rent
const MIN_USD = 0.1;
const FRESH = 32;   // like the app: wait for both feeds <= 32 s old before sending (program limit 60 s)
const MAX_CONF_PCT = 2;
const PYTH_PROXY = process.env.PYTH_PROXY_URL ?? ""; // optional second price read, only logged

const ts = () => new Date().toLocaleString("sv-SE", { timeZone: "America/New_York" }) + " ET";
const log = (s) => { try { fs.appendFileSync(LOG, ts() + " " + s + "\n"); } catch {} };

if (!fs.existsSync(KEYPAIR)) { console.error("keypair not found: " + KEYPAIR + " (set KEEPER_KEYPAIR)"); process.exit(1); }
const keeper = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(KEYPAIR, "utf8"))));
if (keeper.publicKey.toBase58() === "6VYbGJAt9i8uR7jFANViHzdvUEKx3WMdjjeaPphjX1eW") throw new Error("refusing to run with the upgrade authority key");

// RPC failover: rotate on network errors, HTTP errors (429/5xx) and "indexed requests" refusals (getProgramAccounts)
let rpcIdx = 0;
let lastRpc = RPCS[0];
async function failoverFetch(_url, init) {
  let lastErr;
  for (let k = 0; k < RPCS.length; k++) {
    const i = (rpcIdx + k) % RPCS.length;
    try {
      const ctl = new AbortController(); const tm = setTimeout(() => ctl.abort(), 25_000);
      const res = await fetch(RPCS[i], { ...init, signal: ctl.signal }).finally(() => clearTimeout(tm));
      const text = await res.text();
      if (!res.ok) { lastErr = new Error("HTTP " + res.status + " from " + RPCS[i]); continue; }
      if (/Indexed requests require|method not (found|supported)|rate limit/i.test(text.slice(0, 400)) && /"error"/.test(text.slice(0, 400))) { lastErr = new Error("refused by " + RPCS[i]); continue; }
      lastRpc = RPCS[i];
      return new Response(text, { status: res.status, headers: res.headers });
    } catch (e) { lastErr = e; if (k === 0) rpcIdx = (rpcIdx + 1) % RPCS.length; }
  }
  throw lastErr ?? new Error("all RPCs failed");
}
const conn = new Connection(RPCS[0], { commitment: "confirmed", fetch: failoverFetch, disableRetryOnRateLimit: true });

const keeperPos = await PublicKey.createWithSeed(keeper.publicKey, POS_SEED, PROGRAM);
const usdcAta = spl.getAssociatedTokenAddressSync(USDC_MINT, keeper.publicKey);
const wsolAta = spl.getAssociatedTokenAddressSync(L.WSOL_MINT, keeper.publicKey);
let rent = 0;
let known = new Map(); // last good position list, used if getProgramAccounts fails everywhere
let lastHermes = 0, hermesNote = "";


// getProgramAccounts straight to the RPCs that serve it (publicnode refuses indexed calls without a token)
const GPA_RPCS = process.env.GPA_RPC_URLS ? process.env.GPA_RPC_URLS.split(",").map((s) => s.trim()).filter(Boolean) : process.env.RPC_URLS ? [...RPCS] : ["https://solana.api.pocket.network", "https://api.mainnet-beta.solana.com", "https://solana.api.pocket.network"];
async function rawGpa() {
  const body = JSON.stringify({ jsonrpc: "2.0", id: 1, method: "getProgramAccounts", params: [PROGRAM.toBase58(), { encoding: "base64", commitment: "confirmed", filters: [{ dataSize: L.POSITION_SIZE }, { memcmp: { offset: 40, bytes: MARKET.toBase58() } }] }] });
  let last = "";
  for (const u of GPA_RPCS) {
    try {
      const r = await fetch(u, { method: "POST", headers: { "content-type": "application/json" }, body, signal: AbortSignal.timeout(20_000) });
      const j = await r.json();
      if (Array.isArray(j.result)) return j.result;
      last = u.replace("https://", "") + ": " + JSON.stringify(j.error ?? r.status).slice(0, 120);
    } catch (e) { last = u.replace("https://", "") + ": " + String(e?.message ?? e).slice(0, 120); }
  }
  throw new Error("gpa failed " + last);
}

// SOL/USDC prices out of the app's Pyth proxy (Hermes accumulator update): feed id, then price i64, conf u64, expo i32, publish i64 (big endian)
async function proxyPrices() {
  if (!PYTH_PROXY) throw new Error("no proxy");
  const r = await fetch(PYTH_PROXY, { signal: AbortSignal.timeout(10_000) });
  if (!r.ok) throw new Error("proxy http " + r.status);
  const j = await r.json();
  const buf = Buffer.from(j.binary.data[0], "base64");
  return [L.FEED_ID[0], L.FEED_ID[1]].map((id) => {
    const i = buf.indexOf(Buffer.from(id.replace(/^0x/, ""), "hex"));
    if (i < 0) throw new Error("feed missing in proxy update");
    const o = i + 32, expo = buf.readInt32BE(o + 16);
    return { price: Number(buf.readBigInt64BE(o)) * 10 ** expo, t: Number(buf.readBigInt64BE(o + 20)) };
  });
}

async function loadPositions() {
  try {
    const res = await rawGpa();
    const out = [];
    for (const r of res) { try { const st = L.decodePosition(Buffer.from(r.account.data[0], "base64")); if (st.market.equals(MARKET)) out.push({ pubkey: new PublicKey(r.pubkey), state: st }); } catch {} }
    known = new Map(out.map((p) => [p.pubkey.toBase58(), p.pubkey]));
    return { list: out, src: "gpa" };
  } catch (e) {
    if (!known.size) throw e;
    const keys = [...known.values()], out = [];
    for (let i = 0; i < keys.length; i += 100) {
      const infos = await conn.getMultipleAccountsInfo(keys.slice(i, i + 100));
      infos.forEach((inf, j) => { if (inf && inf.owner.equals(PROGRAM)) { try { const st = L.decodePosition(inf.data); if (st.market.equals(MARKET)) out.push({ pubkey: keys[i + j], state: st }); } catch {} } });
    }
    return { list: out, src: "cached(" + String(e.message ?? e).slice(0, 60) + ")" };
  }
}

async function readCore() {
  const [mi, f0, f1, kp, ku, kw] = await conn.getMultipleAccountsInfo([MARKET, FEEDS[0], FEEDS[1], keeperPos, usdcAta, wsolAta]);
  if (!mi) throw new Error("market account missing");
  const now = Math.floor(Date.now() / 1000);
  const p0 = decodePrice(f0.data, now), p1 = decodePrice(f1.data, now);
  const lamports = BigInt(await conn.getBalance(keeper.publicKey));
  const tokAmt = (inf) => inf ? spl.AccountLayout.decode(inf.data).amount : 0n;
  return { raw: L.decodeMarket(mi.data), handle: L.marketFromAccount(PROGRAM, MARKET, mi.data, USDC_MINT), p: [p0, p1], now,
    keeper: { lamports, usdc: tokAmt(ku), wsol: tokAmt(kw), wsolExists: !!kw, positionInfo: kp, position: kp && kp.owner.equals(PROGRAM) && kp.data.length === L.POSITION_SIZE ? L.decodePosition(kp.data) : null } };
}

async function hermesRef() {
  if (Date.now() - lastHermes < 30_000) return hermesNote;
  lastHermes = Date.now();
  try {
    const v = await proxyPrices();
    const now = Math.floor(Date.now() / 1000);
    hermesNote = " proxy SOL=$" + v[0].price.toFixed(3) + " age" + (now - v[0].t) + "s USDC=$" + v[1].price.toFixed(5);
  } catch (e) { hermesNote = " proxy=err(" + String(e?.message ?? e).slice(0, 40) + ")"; }
  return hermesNote;
}

async function tryLiquidate(target) {
  // wait for fresh feeds, then re-read everything
  let c;
  for (let i = 0; i < 35; i++) {
    c = await readCore();
    if (Math.max(c.p[0].age, c.p[1].age) <= FRESH) break;
    await new Promise((r) => setTimeout(r, 2000));
  }
  if (Math.max(c.p[0].age, c.p[1].age) > FRESH) return log("ACTION skip " + target.toBase58() + " prices not fresh (ages " + c.p[0].age + "/" + c.p[1].age + ")");
  if (c.p[0].confPct > MAX_CONF_PCT || c.p[1].confPct > MAX_CONF_PCT) return log("ACTION skip " + target.toBase58() + " confidence too wide");
  const px = { 0: c.p[0].price, 1: c.p[1].price };
  const info = await conn.getAccountInfo(target);
  if (!info) return log("ACTION skip " + target.toBase58() + " account gone");
  const row = assess(c.raw, c.now, [{ pubkey: target, state: L.decodePosition(info.data) }], px)[0];
  if (!row.liquidatable) return log("ACTION skip " + target.toBase58() + " healthy again at fresh prices (" + row.health.toFixed(4) + ")");
  if (!rent) rent = await conn.getMinimumBalanceForRentExemption(L.POSITION_SIZE);
  const owes = { 0: !!(c.keeper.position && c.keeper.position.debtPrincipal[0] > 0n), 1: !!(c.keeper.position && c.keeper.position.debtPrincipal[1] > 0n) };
  const solSpend = c.keeper.lamports + c.keeper.wsol - SOL_RESERVE - BigInt(rent) - 2_100_000n; // minus position rent and wSOL ATA rent
  let p = plan(row, c.raw, { pubkey: keeper.publicKey, spend: { 0: solSpend > 0n ? solSpend : 0n, 1: c.keeper.usdc }, owes }, px, MIN_USD);
  if (p.skip) return log("ACTION skip " + target.toBase58() + " health " + row.health.toFixed(4) + " debt $" + row.debtUsd.toFixed(2) + ": " + p.skip);
  const k = { pubkey: keeper.publicKey, position: keeperPos, positionInfo: c.keeper.positionInfo, usdcAta, wsolAta, wsolExists: c.keeper.wsolExists, wsolBal: c.keeper.wsol, rent };
  for (let attempt = 0; attempt < 3; attempt++) {
    const ixs = buildIxs(c.handle, target, p, k);
    const { blockhash, lastValidBlockHeight } = await conn.getLatestBlockhash("confirmed");
    const tx = new Transaction({ feePayer: keeper.publicKey, blockhash, lastValidBlockHeight }).add(...ixs);
    tx.sign(keeper);
    const sim = await conn.simulateTransaction(tx);
    if (sim.value.err) {
      const code = JSON.stringify(sim.value.err).match(/"Custom":(\d+)/);
      log("ACTION sim-fail " + target.toBase58() + " repay " + toNum(p.repay, p.debtAsset) + " " + SYM[p.debtAsset] + " err " + JSON.stringify(sim.value.err) + (code ? " (" + L.errorName(+code[1]) + ")" : ""));
      if (p.repay > 1n) { p = { ...p, repay: p.repay / 2n }; continue; }
      return;
    }
    const sig = await conn.sendRawTransaction(tx.serialize(), { skipPreflight: true, maxRetries: 5 });
    log("ACTION sent " + target.toBase58() + " repay " + toNum(p.repay, p.debtAsset) + " " + SYM[p.debtAsset] + " for " + SYM[p.colAsset] + " health " + row.health.toFixed(4) + " sig " + sig);
    const conf = await conn.confirmTransaction({ signature: sig, blockhash, lastValidBlockHeight }, "confirmed").catch((e) => ({ value: { err: String(e.message ?? e) } }));
    log("ACTION " + (conf.value.err ? "FAILED " + JSON.stringify(conf.value.err) : "confirmed") + " " + sig);
    fs.appendFileSync(DIR + "/liquidations.txt", ts() + " " + target.toBase58() + " " + sig + " " + (conf.value.err ? "failed" : "ok") + "\n");
    return;
  }
}

async function scan() {
  const t0 = Date.now();
  const [pos, c] = await Promise.all([loadPositions(), readCore()]);
  const px = { 0: c.p[0].price, 1: c.p[1].price };
  const rows = assess(c.raw, c.now, pos.list, px);
  const withDebt = rows.filter((r) => r.debtUsd > 0);
  const worst = withDebt.sort((a, b) => a.health - b.health)[0];
  const bad = rows.filter((r) => r.liquidatable && !r.state.owner.equals(keeper.publicKey));
  const h = await hermesRef();
  log("scan positions=" + pos.list.length + " (" + pos.src + ") withDebt=" + withDebt.length + " worstHealth=" + (worst ? worst.health.toFixed(4) + " " + worst.pubkey.toBase58().slice(0, 8) : "none") +
    " liquidatable=" + bad.length + " SOL=$" + px[0].toFixed(3) + " age" + c.p[0].age + "s USDC=$" + px[1].toFixed(5) + " age" + c.p[1].age + "s" + h +
    " keeper=" + (Number(c.keeper.lamports) / 1e9).toFixed(4) + "SOL/" + (Number(c.keeper.usdc) / 1e6).toFixed(4) + "USDC rpc=" + lastRpc.replace("https://", "") + " " + (Date.now() - t0) + "ms");
  for (const r of bad) { try { await tryLiquidate(r.pubkey); } catch (e) { log("ERROR liquidate " + r.pubkey.toBase58() + ": " + String(e?.message ?? e).slice(0, 300)); } }
}

process.on("uncaughtException", (e) => log("ERROR uncaught: " + String(e?.message ?? e).slice(0, 300)));
process.on("unhandledRejection", (e) => log("ERROR unhandled: " + String(e?.message ?? e).slice(0, 300)));
log("start keeper=" + keeper.publicKey.toBase58() + " keeperPosition=" + keeperPos.toBase58() + " pid=" + process.pid);
for (;;) {
  try { await scan(); } catch (e) { log("ERROR scan: " + String(e?.message ?? e).slice(0, 300)); rpcIdx = (rpcIdx + 1) % RPCS.length; }
  await new Promise((r) => setTimeout(r, SCAN_MS));
}
