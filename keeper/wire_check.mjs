import fs from "node:fs";
import { fileURLToPath } from "node:url";
import { L, web3, spl, buildIxs, POS_SEED } from "./core.mjs";
const { Connection, PublicKey, Keypair, Transaction } = web3;
const RPC = (process.env.RPC_URLS || "https://solana.api.pocket.network").split(",")[0].trim();
const conn = new Connection(RPC, "confirmed");
const KEYPAIR = process.env.KEEPER_KEYPAIR || fileURLToPath(new URL("./keeper.json", import.meta.url));
const keeper = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(KEYPAIR, "utf8"))));
if (keeper.publicKey.toBase58() === "6VYbGJAt9i8uR7jFANViHzdvUEKx3WMdjjeaPphjX1eW") throw new Error("refusing to run with the upgrade authority key");
const PROGRAM = new PublicKey("3r1UhB9X1UptGmX7vbVLw4MovTGEixGwfT8aqSqxuRbo"), MARKET = new PublicKey("BQtWMg3yi3JGe9LdVVZ6WbA6AY6B6GHkPKxpZ1V9YVSH");
const mi = await conn.getAccountInfo(MARKET);
const h = L.marketFromAccount(PROGRAM, MARKET, mi.data, L.USDC_MINT.mainnet);
const pos = await PublicKey.createWithSeed(keeper.publicKey, POS_SEED, PROGRAM);
const k = { pubkey: keeper.publicKey, position: pos, positionInfo: await conn.getAccountInfo(pos), usdcAta: spl.getAssociatedTokenAddressSync(L.USDC_MINT.mainnet, keeper.publicKey), wsolAta: spl.getAssociatedTokenAddressSync(L.WSOL_MINT, keeper.publicKey), wsolExists: false, wsolBal: 0n, rent: await conn.getMinimumBalanceForRentExemption(128) };
for (const [t, da] of [["67XiFM8oVwrJvQoY2xv4FLDSBYUUXkkMQhsegU3SbDuq", 1], ["67XiFM8oVwrJvQoY2xv4FLDSBYUUXkkMQhsegU3SbDuq", 0]]) {
  const ixs = buildIxs(h, new PublicKey(t), { debtAsset: da, colAsset: 1 - da, repay: da ? 100000n : 1000000n }, k);
  const { blockhash } = await conn.getLatestBlockhash();
  const tx = new Transaction({ feePayer: keeper.publicKey, recentBlockhash: blockhash }).add(...ixs); tx.sign(keeper);
  const s = await conn.simulateTransaction(tx);
  const code = JSON.stringify(s.value.err).match(/"Custom":(\d+)/);
  console.log("mainnet sim liquidate", t.slice(0, 8), "debt", da ? "USDC" : "SOL", "->", JSON.stringify(s.value.err), code ? L.errorName(+code[1]) : "", "units", s.value.unitsConsumed);
  console.log((s.value.logs || []).filter(l => /Program log|failed/.test(l)).slice(-3).join(" | "));
}
