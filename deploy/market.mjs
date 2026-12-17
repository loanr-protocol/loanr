// Market setup and the small live check, used by deploy/deploy.sh.
//   node deploy/market.mjs create   <rpc> <payer.json> <keysDir> <programId>
//   node deploy/market.mjs livetest <rpc> <payer.json> <keysDir> <programId> <lamports>
//   node deploy/market.mjs show     <rpc> <keysDir> <programId>
// keysDir holds market.json, sol-vault.json and usdc-vault.json (made before deploy, so the
// addresses are known in advance). Writes one JSON line per step to stdout.
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { L, web3, spl } from "../keeper/core.mjs";
const { Connection, Keypair, PublicKey, Transaction, SystemProgram, ComputeBudgetProgram, sendAndConfirmTransaction } = web3;

const ROOT = path.join(path.dirname(fileURLToPath(import.meta.url)), "..");
const brand = Object.fromEntries(fs.readFileSync(path.join(ROOT, "brand.env"), "utf8").split("\n")
  .filter((l) => /^[A-Z_]+=/.test(l)).map((l) => [l.slice(0, l.indexOf("=")), l.slice(l.indexOf("=") + 1)]));
const POS_SEED = brand.POSITION_SEED;
const load = (f) => Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(f, "utf8"))));
const out = (o) => console.log(JSON.stringify(o, (k, v) => (typeof v === "bigint" ? v.toString() : v)));
const CU_PRICE = Number(process.env.CU_PRICE ?? 50_000); // micro-lamports per compute unit

const [cmd, rpc, ...rest] = process.argv.slice(2);
const conn = new Connection(rpc, "confirmed");
const USDC_MINT = L.USDC_MINT.mainnet;

async function send(ixs, signers, label) {
  const tx = new Transaction().add(ComputeBudgetProgram.setComputeUnitLimit({ units: 300_000 }),
    ComputeBudgetProgram.setComputeUnitPrice({ microLamports: CU_PRICE }), ...ixs);
  const sig = await sendAndConfirmTransaction(conn, tx, signers, { commitment: "confirmed", maxRetries: 20 });
  out({ step: label, sig });
  return sig;
}

async function handle(keysDir, programId) {
  const market = load(path.join(keysDir, "market.json")).publicKey;
  const info = await conn.getAccountInfo(market);
  if (!info) throw new Error("market account does not exist yet");
  return L.marketFromAccount(programId, market, info.data, USDC_MINT);
}

if (cmd === "create") {
  const [payerF, keysDir, pid] = rest;
  const payer = load(payerF), programId = new PublicKey(pid);
  const mk = load(path.join(keysDir, "market.json")), sv = load(path.join(keysDir, "sol-vault.json")), uv = load(path.join(keysDir, "usdc-vault.json"));
  if (await conn.getAccountInfo(mk.publicKey)) throw new Error("market account already exists: " + mk.publicKey.toBase58());
  const marketRent = await conn.getMinimumBalanceForRentExemption(L.MARKET_SIZE);
  const tokenAccountRent = await conn.getMinimumBalanceForRentExemption(165);
  const r = L.createMarketIxs({ programId, payer: payer.publicKey, market: mk, solVault: sv, usdcVault: uv, usdcMint: USDC_MINT, marketRent, tokenAccountRent });
  // create the market account, both vaults and InitMarket in ONE transaction, so nobody can init it first
  await send(r.instructions, [payer, ...r.signers], "create market + vaults + InitMarket");
  const st = L.decodeMarket((await conn.getAccountInfo(mk.publicKey)).data);
  out({ step: "market", market: mk.publicKey.toBase58(), authority: r.market.authority.toBase58(), bump: r.market.bump,
    solVault: st.solVault.toBase58(), usdcVault: st.usdcVault.toBase58(), lastAccrual: st.lastAccrual, rentPaid: marketRent + 2 * tokenAccountRent });
} else if (cmd === "livetest") {
  // deposit a little SOL into the market and take it all back (no loan, so no price is read)
  const [payerF, keysDir, pid, lamportsS] = rest;
  const payer = load(payerF), programId = new PublicKey(pid), amount = BigInt(lamportsS);
  const m = await handle(keysDir, programId);
  const position = await PublicKey.createWithSeed(payer.publicKey, POS_SEED, programId);
  const wsol = spl.getAssociatedTokenAddressSync(L.WSOL_MINT, payer.publicKey);
  const posRent = await conn.getMinimumBalanceForRentExemption(L.POSITION_SIZE);
  const before = await conn.getBalance(payer.publicKey);
  const ixs = [spl.createAssociatedTokenAccountIdempotentInstruction(payer.publicKey, wsol, payer.publicKey, L.WSOL_MINT), ...L.wrapSolIxs(payer.publicKey, wsol, amount)];
  if (!(await conn.getAccountInfo(position)))
    ixs.push(SystemProgram.createAccountWithSeed({ fromPubkey: payer.publicKey, basePubkey: payer.publicKey, seed: POS_SEED, newAccountPubkey: position, lamports: posRent, space: L.POSITION_SIZE, programId }));
  ixs.push(L.depositIx(m, { owner: payer.publicKey, position, asset: L.SOL, userToken: wsol, amount }));
  await send(ixs, [payer], "live test: deposit " + amount + " lamports of SOL");
  const p1 = L.decodePosition((await conn.getAccountInfo(position)).data);
  const vault1 = BigInt((await conn.getTokenAccountBalance(m.solVault)).value.amount);
  out({ step: "after deposit", positionShares: p1.shares[0], solVault: vault1 });
  await send([L.withdrawIx(m, { owner: payer.publicKey, position, asset: L.SOL, userToken: wsol, shares: "all" }),
    spl.createCloseAccountInstruction(wsol, payer.publicKey, payer.publicKey)], [payer], "live test: withdraw all + unwrap");
  const p2 = L.decodePosition((await conn.getAccountInfo(position)).data);
  const vault2 = BigInt((await conn.getTokenAccountBalance(m.solVault)).value.amount);
  const after = await conn.getBalance(payer.publicKey);
  const ok = p2.shares[0] === 0n && vault2 === 0n;
  out({ step: "after withdraw", ok, positionShares: p2.shares[0], solVault: vault2, position: position.toBase58(), spentLamports: before - after });
  if (!ok) process.exit(1);
} else if (cmd === "show") {
  const [keysDir, pid] = rest;
  const m = await handle(keysDir, new PublicKey(pid));
  const st = L.decodeMarket((await conn.getAccountInfo(m.market)).data);
  out({ market: m.market.toBase58(), authority: m.authority.toBase58(), solVault: m.solVault.toBase58(), usdcVault: m.usdcVault.toBase58(), reserves: st.reserves });
} else {
  console.error("usage: node deploy/market.mjs create|livetest|show ...");
  process.exit(2);
}
