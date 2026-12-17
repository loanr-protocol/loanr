// Full lending walk-through on a LOCAL test validator (started by deploy/run-local.sh).
//   node deploy/local-lending-test.mjs <rpc> <accounts.json> <result.json>
// accounts.json (written by deploy/prep_accounts.py) names the program, the test USDC mint authority
// key and the Pyth price accounts: the real mainnet ones (cloned as they are) and copies of them with
// a fresh publish time, a stale one, and one with the SOL price cut (the "price move").
import fs from "node:fs";
import { L, web3, spl } from "../keeper/core.mjs";
const { Connection, Keypair, PublicKey, Transaction, SystemProgram, ComputeBudgetProgram, sendAndConfirmTransaction, LAMPORTS_PER_SOL } = web3;

const [rpc, accFile, outFile] = process.argv.slice(2);
const A = JSON.parse(fs.readFileSync(accFile, "utf8"));
const conn = new Connection(rpc, "confirmed");
const pk = (s) => new PublicKey(s);
const kp = (f) => Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(f, "utf8"))));
const programId = pk(A.programId), USDC = L.USDC_MINT.mainnet, mintAuth = kp(A.usdcMintAuthorityKey);
const P = { fresh: { pythSol: pk(A.freshSol), pythUsdc: pk(A.freshUsdc) }, crash: { pythSol: pk(A.crashSol), pythUsdc: pk(A.freshUsdc) },
  stale: { pythSol: pk(A.staleSol), pythUsdc: pk(A.freshUsdc) }, real: { pythSol: pk(A.realSol), pythUsdc: pk(A.realUsdc) },
  wrongFeed: { pythSol: pk(A.freshUsdc), pythUsdc: pk(A.freshUsdc) } };
const results = []; let failed = 0;
const rec = (name, pass, detail = {}) => { results.push({ name, pass, ...detail }); if (!pass) failed++; console.log((pass ? "PASS " : "FAIL ") + name + " " + JSON.stringify(detail, (k, v) => (typeof v === "bigint" ? v.toString() : v))); };

async function send(ixs, signers) {
  const tx = new Transaction().add(ComputeBudgetProgram.setComputeUnitLimit({ units: 400_000 }), ...ixs);
  return sendAndConfirmTransaction(conn, tx, signers, { commitment: "confirmed" });
}
async function expectErr(name, code, ixs, signers) {
  try { await send(ixs, signers); rec(name, false, { expected: L.errorName(code), got: "success" }); }
  catch (e) {
    const s = String(e?.message ?? e) + " " + (e?.logs ?? e?.transactionLogs ?? []).join(" ");
    const m = s.match(/custom program error: 0x([0-9a-f]+)/i); const got = m ? parseInt(m[1], 16) : null;
    rec(name, got === code, { expected: L.errorName(code), got: got === null ? s.slice(0, 160) : L.errorName(got) });
  }
}
const tok = async (a) => BigInt((await conn.getTokenAccountBalance(a)).value.amount);
const mkt = async () => L.decodeMarket((await conn.getAccountInfo(m.market)).data);
const pos = async (p) => L.decodePosition((await conn.getAccountInfo(p)).data);
async function clockNow() { const i = await conn.getAccountInfo(pk("SysvarC1ock11111111111111111111111111111111")); return Number(i.data.readBigInt64LE(32)); }

async function user(sol) {
  const k = Keypair.generate();
  const sig = await conn.requestAirdrop(k.publicKey, sol * LAMPORTS_PER_SOL);
  await conn.confirmTransaction(sig, "confirmed");
  const posKp = Keypair.generate();
  return { k, posKp, pos: posKp.publicKey, usdc: spl.getAssociatedTokenAddressSync(USDC, k.publicKey), wsol: spl.getAssociatedTokenAddressSync(L.WSOL_MINT, k.publicKey) };
}
async function giveUsdc(u, amount) {
  await send([spl.createAssociatedTokenAccountIdempotentInstruction(u.k.publicKey, u.usdc, u.k.publicKey, USDC),
    spl.createMintToCheckedInstruction(USDC, u.usdc, mintAuth.publicKey, amount, 6)], [u.k, mintAuth]);
}
async function wrap(u, lamports) {
  await send([spl.createAssociatedTokenAccountIdempotentInstruction(u.k.publicKey, u.wsol, u.k.publicKey, L.WSOL_MINT), ...L.wrapSolIxs(u.k.publicKey, u.wsol, lamports)], [u.k]);
}
async function firstDeposit(u, asset, amount) {
  const posRent = await conn.getMinimumBalanceForRentExemption(L.POSITION_SIZE);
  const r = L.openPositionAndDepositIxs(m, { owner: u.k.publicKey, position: u.posKp, asset, userToken: asset === 0 ? u.wsol : u.usdc, amount, positionRent: posRent });
  await send(r.instructions, [u.k, ...r.signers]);
}

// ---- market
const admin = await user(5);
const mk = Keypair.generate(), sv = Keypair.generate(), uv = Keypair.generate();
const c = L.createMarketIxs({ programId, payer: admin.k.publicKey, market: mk, solVault: sv, usdcVault: uv, usdcMint: USDC,
  marketRent: await conn.getMinimumBalanceForRentExemption(L.MARKET_SIZE), tokenAccountRent: await conn.getMinimumBalanceForRentExemption(165) });
const m = c.market;
await send(c.instructions, [admin.k, ...c.signers]);
rec("create market + InitMarket in one transaction", (await mkt()).reserves[0].borrowIndex === L.INDEX_ONE, { market: m.market.toBase58() });
try { await send([L.initMarketIx(m)], [admin.k]); rec("InitMarket a second time is refused", false, { got: "success" }); }
catch (e) { rec("InitMarket a second time is refused", true, { got: String(e?.message ?? e).match(/Error[^.]*|0x[0-9a-f]+/i)?.[0] ?? "error" }); }

const t0 = await clockNow();
rec("validator clock within the fresh price window", Math.abs(t0 - A.freshPublish) <= 60, { clock: t0, freshPublish: A.freshPublish });

// ---- supply
const alice = await user(2), bob = await user(30), carol = await user(10);
await giveUsdc(alice, 5_000_000_000n);
await firstDeposit(alice, 1, 5_000_000_000n);
rec("alice supplies 5,000 USDC", (await tok(m.usdcVault)) === 5_000_000_000n && (await pos(alice.pos)).shares[1] === 5_000_000_000n);
await wrap(bob, 10n * 1_000_000_000n);
await firstDeposit(bob, 0, 10n * 1_000_000_000n);
rec("bob supplies 10 SOL", (await tok(m.solVault)) === 10_000_000_000n && (await pos(bob.pos)).shares[0] === 10_000_000_000n);

// ---- borrow limit, priced exactly like the program: collateral at price - conf, debt at price + conf
const lo0 = BigInt(A.solPrice) - BigInt(A.solConf), hi1 = BigInt(A.usdcPrice) + BigInt(A.usdcConf);
const limitUsd = (10_000_000_000n * lo0 / 1_000_000_000n) * 7000n / 10000n;
const bMax = limitUsd * 1_000_000n / hi1;
await spl.getOrCreateAssociatedTokenAccount(conn, bob.k, USDC, bob.k.publicKey);
const bp = { owner: bob.k.publicKey, position: bob.pos, asset: 1, userToken: bob.usdc };
await expectErr("borrow over the limit (limit + 1 USDC) fails", 9, [L.borrowIx(m, { ...bp, amount: bMax + 1_000_000n, ...P.fresh })], [bob.k]);
await expectErr("borrow with a stale SOL price fails", 7, [L.borrowIx(m, { ...bp, amount: 1_000_000n, ...P.stale })], [bob.k]);
await expectErr("borrow with the USDC feed in the SOL slot fails", 6, [L.borrowIx(m, { ...bp, amount: 1_000_000n, ...P.wrongFeed })], [bob.k]);
await send([L.borrowIx(m, { ...bp, amount: bMax, ...P.fresh })], [bob.k]);
rec("borrow exactly at the limit works", (await tok(bob.usdc)) === bMax, { borrowedUsdc: Number(bMax) / 1e6, limitUsd: Number(limitUsd) / 1e8 });
await expectErr("one more USDC past the limit fails", 9, [L.borrowIx(m, { ...bp, amount: 1_000_000n, ...P.fresh })], [bob.k]);
await expectErr("withdraw all SOL while in debt fails", 9, [L.withdrawIx(m, { owner: bob.k.publicKey, position: bob.pos, asset: 0, userToken: bob.wsol, shares: "all", ...P.fresh })], [bob.k]);
await expectErr("borrow SOL against SOL (same asset) fails", 17, [L.borrowIx(m, { owner: bob.k.publicKey, position: bob.pos, asset: 0, userToken: bob.wsol, amount: 1_000_000n, ...P.fresh })], [bob.k]);

// ---- the real mainnet price accounts, cloned unchanged: works only while they are under 60 s old
await wrap(carol, 2n * 1_000_000_000n);
await firstDeposit(carol, 0, 1_000_000_000n);
await spl.getOrCreateAssociatedTokenAccount(conn, carol.k, USDC, carol.k.publicKey);
const ageNow = (await clockNow()) - A.realSolPublish;
try {
  await send([L.borrowIx(m, { owner: carol.k.publicKey, position: carol.pos, asset: 1, userToken: carol.usdc, amount: 1_000_000n, ...P.real })], [carol.k]);
  rec("borrow 1 USDC priced by the real cloned Pyth accounts", ageNow <= 60, { outcome: "accepted", priceAgeSeconds: ageNow });
} catch (e) {
  const code = parseInt((String(e?.message) + (e?.logs ?? []).join(" ")).match(/custom program error: 0x([0-9a-f]+)/i)?.[1] ?? "-1", 16);
  rec("real cloned Pyth accounts: refused only because they are older than 60 s", code === 7 && ageNow > 60, { outcome: L.errorName(code), priceAgeSeconds: ageNow });
}

// ---- repay
const d0 = (await pos(bob.pos)).debtPrincipal[1];
await send([L.repayIx(m, { payer: bob.k.publicKey, position: bob.pos, asset: 1, payerToken: bob.usdc, amount: 20_000_000n })], [bob.k]);
const d1 = (await pos(bob.pos)).debtPrincipal[1];
rec("repay 20 USDC lowers the debt", d1 < d0 && d0 - d1 <= 20_000_000n && d0 - d1 >= 19_990_000n, { before: Number(d0) / 1e6, after: Number(d1) / 1e6 });

// ---- liquidation
await giveUsdc(carol, 1_000_000_000n);
const lp = { liquidator: carol.k.publicKey, position: bob.pos, liquidatorPosition: carol.pos, debtAsset: 1, collateralAsset: 0, liquidatorDebtToken: carol.usdc };
await expectErr("liquidating a healthy position fails", 10, [L.liquidateIx(m, { ...lp, amount: 10_000_000n, ...P.fresh })], [carol.k]);
const debtNow = (await pos(bob.pos)).debtPrincipal[1];
await expectErr("after the SOL price drop: repaying more than 50% of the debt fails", 11, [L.liquidateIx(m, { ...lp, amount: debtNow, ...P.crash })], [carol.k]);
const bobBefore = await pos(bob.pos), carolBefore = await pos(carol.pos), carolUsdc0 = await tok(carol.usdc);
const repay = bobBefore.debtPrincipal[1] * 5000n / 10000n - 1_000n;
await send([L.liquidateIx(m, { ...lp, amount: repay, ...P.crash })], [carol.k]);
const bobAfter = await pos(bob.pos), carolAfter = await pos(carol.pos);
const seized = carolAfter.shares[0] - carolBefore.shares[0];
const crashLo = BigInt(A.crashPrice);
const expectSeized = (repay * BigInt(A.usdcPrice) / 1_000_000n) * 10500n / 10000n * 1_000_000_000n / crashLo;
rec("after a 40% SOL price drop, liquidation works with the 5% bonus", seized > 0n && bobAfter.shares[0] === bobBefore.shares[0] - seized &&
  carolUsdc0 - (await tok(carol.usdc)) === repay && seized <= expectSeized + 2n && seized >= expectSeized * 999n / 1000n,
  { repaidUsdc: Number(repay) / 1e6, seizedSol: Number(seized) / 1e9, expectedSol: Number(expectSeized) / 1e9, bobDebtAfter: Number(bobAfter.debtPrincipal[1]) / 1e6 });

// ---- everyone exits
await send([L.repayIx(m, { payer: carol.k.publicKey, position: carol.pos, asset: 1, payerToken: carol.usdc, amount: "all" })], [carol.k]);
const cw0 = await tok(carol.wsol);
await send([L.withdrawIx(m, { owner: carol.k.publicKey, position: carol.pos, asset: 0, userToken: carol.wsol, shares: "all", ...P.fresh })], [carol.k]);
rec("liquidator withdraws its SOL (deposit + seized)", (await tok(carol.wsol)) - cw0 >= 1_000_000_000n + seized - 2n, { got: Number((await tok(carol.wsol)) - cw0) / 1e9 });
await giveUsdc(bob, 50_000_000n);
await send([L.repayIx(m, { payer: bob.k.publicKey, position: bob.pos, asset: 1, payerToken: bob.usdc, amount: "all" })], [bob.k]);
rec("bob repays everything", (await pos(bob.pos)).debtPrincipal[1] === 0n);
const bw0 = await tok(bob.wsol);
await send([L.withdrawIx(m, { owner: bob.k.publicKey, position: bob.pos, asset: 0, userToken: bob.wsol, shares: "all", ...P.fresh })], [bob.k]);
rec("bob withdraws his remaining SOL", (await tok(bob.wsol)) - bw0 >= 10_000_000_000n - seized - 2n, { got: Number((await tok(bob.wsol)) - bw0) / 1e9 });
await expectErr("withdraw someone else's position fails", 16, [L.withdrawIx(m, { owner: carol.k.publicKey, position: alice.pos, asset: 1, userToken: carol.usdc, shares: "all", ...P.fresh })], [carol.k]);
const aw0 = await tok(alice.usdc);
await send([L.withdrawIx(m, { owner: alice.k.publicKey, position: alice.pos, asset: 1, userToken: alice.usdc, shares: "all", ...P.fresh })], [alice.k]);
const aliceGot = (await tok(alice.usdc)) - aw0;
rec("alice withdraws her USDC plus interest", aliceGot >= 5_000_000_000n, { got: Number(aliceGot) / 1e6 });

const st = await mkt();
const vs = await tok(m.solVault), vu = await tok(m.usdcVault);
rec("vaults hold at least the tracked cash", vs >= st.reserves[0].cash && vu >= st.reserves[1].cash,
  { solVault: vs, solCash: st.reserves[0].cash, usdcVault: vu, usdcCash: st.reserves[1].cash, usdcProtocolReserve: st.reserves[1].protocolReserve });
const t1 = await clockNow();
rec("all priced steps ran inside the fresh price window", t1 - A.freshPublish <= 60, { clockEnd: t1 });

fs.writeFileSync(outFile, JSON.stringify({ rpc, programId: A.programId, market: m.market.toBase58(), passed: results.length - failed, failed, results }, (k, v) => (typeof v === "bigint" ? v.toString() : v), 2));
console.log(`${results.length - failed} passed, ${failed} failed`);
process.exit(failed ? 1 : 0);
