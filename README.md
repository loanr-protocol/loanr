# Loanr

Loanr is a lending market for SOL and USDC on Solana. The program is written in Lean 4 and compiled to sBPF with lean-svm (pinned commit `2d2d362`). Ticker: $LOANR.

The name lives in one file, `brand.env`; after changing it run `./scripts/apply-brand.sh`, then rebuild and re-check (the name is also in the Lean module names).

| | |
|---|---|
| Mainnet program | `3r1UhB9X1UptGmX7vbVLw4MovTGEixGwfT8aqSqxuRbo` (not deployed yet) |
| Market | `BQtWMg3yi3JGe9LdVVZ6WbA6AY6B6GHkPKxpZ1V9YVSH` (created by `deploy/deploy.sh`) |
| SHA-256 of `build/loanr.so` (29,144 bytes) | `e9df355e044673e8e33c58b80bab2859d8c38730b11fb3e041b1e21ecd973249` |
| SHA-256 with trailing zeros removed (29,129 bytes) | `2535fa06a1dfeaaa8899098cc92e9184ee69cbdc6b9ef038893747e8d3f3fdd1` |
| Proof audit | 389 theorems, 0 `sorryAx`; only `propext`, `Classical.choice`, `Quot.sound` |
| Top theorem | `Loanr.Proofs.Final.loanr_solvency_final` |
| Upgrade authority | removed by `deploy/deploy.sh` right after the launch checks (frozen) |

## Market rules (fixed in `Loanr/Params.lean`, no instruction can change them)

- Assets: SOL (wrapped SOL mint) and USDC (`EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v`).
- Borrow limit 70% on SOL, 80% on USDC. Liquidation past 78% / 85%. Liquidation bonus 5% on SOL collateral, 4% on USDC. At most 50% of a debt per liquidation.
- Rate curve: 1% base, 10% at 80% use, 50% at 100%. 10% of interest kept as reserve.
- Pyth prices (SOL/USD and USDC/USD feed ids), refused if older than 60 s or with confidence wider than 2%.
- Deposit caps: 10,000 SOL and 1,000,000 USDC.
- No admin key, no authority in any account, six instructions: InitMarket, Deposit, Withdraw, Borrow, Repay, Liquidate.

## Layout

| Path | What |
|---|---|
| `brand.env` | The project name, ticker and position seed (the one place to rename) |
| `Loanr/` | Program source (Lean 4): parameters, account layouts, Pyth checks, math, handlers, entrypoint |
| `LoanrProofs/` | Source-level proofs about the program's own Lean code (`Audit.lean` prints the axioms) |
| `build.sh` | Builds `build/loanr.so` with lean-svm `--certify` |
| `scripts/check-proofs.sh` | Builds the proofs and runs the axiom audit |
| `scripts/replay-proofs.sh` | Fresh kernel replay (`leanchecker --fresh`), axiom audit and source scan |
| `scripts/audit-binary.py` | sBPF binary and syscall audit |
| `scripts/verify-onchain.py` | Hashes the live mainnet program and compares it with the build |
| `tests/` | Upstream Rust LiteSVM tests, reference model and fuzzer |
| `deploy/deploy.sh` | Mainnet launch: deploy, create the market, live check, freeze (needs `--i-have-gary-go`) |
| `deploy/run-local.sh` | Local validator rehearsal and lending walk-through with real Pyth accounts |
| `keeper/` | Open liquidation bot |
| `docs/VERIFICATION.md` | Verification checks, commands and recorded results |

## Build

Needs Lean 4.36.0 (`lean-toolchain`), through elan or a plain toolchain folder on `PATH`.

```bash
./build.sh
```

The printed SHA-256 must be `e9df355e044673e8e33c58b80bab2859d8c38730b11fb3e041b1e21ecd973249`. The proof build peaks near 11 GB of memory in one file (`InitVaults.lean`).

```bash
./scripts/check-proofs.sh      # expected last line: OK: 389 theorems, 0 sorryAx
cd tests && ./run.sh           # expected: 135 passed, 0 failed (needs Rust stable)
```

## What is proven

All proofs are source level: they are about the program's own Lean code as compiled by Lean, not about the sBPF bytecode.

- **Vault movement.** Every Deposit, Repay, Borrow, Withdraw and Liquidate moves the vault balance and the tracked cash by the same amount, and that amount is tied to the signed instruction data (`VM*.lean`, `DataTie.lean`).
- **Shares.** Every instruction keeps the sum of position shares equal to the reserve's total shares (`GlobalShares.lean`, `Gap3.lean`).
- **InitMarket.** After InitMarket every reserve accounting field is 0, the vaults are empty, the market is marked, and InitMarket cannot run twice (`InitFull.lean`, `InitAudit.lean`).
- **Gates.** Borrow stays within the borrow limit, withdraw stays within its bound, liquidation only runs on an unhealthy position, and stale prices are rejected (`Gates.lean`, `Handler*.lean`).
- **Asset checks.** The asset byte is 0 or 1 on every successful instruction; this is proved from the program's checks, not assumed (`Assets.lean`).
- **Run level.** `Final.loanr_solvency_final`: after InitMarket and any number of later steps, book shares sum to total shares, positions outside the book hold 0 shares, tracked cash is at most the vault balance in each asset, and all pro-rata claims fit in supplier assets. It also states the InitMarket facts.

## Assumptions

The run-level result holds given these runtime and modeling facts, which are not proved here:

- **Memory layout.** Accounts sit at least 500 bytes apart in account memory, and the stack is below the accounts (the Solana input buffer layout).
- **Token program.** Calls to the token program behave like SPL Token.
- **Untouched accounts.** Accounts not passed to an instruction keep their bytes.
- **No outside debit.** Nothing outside the program moves tokens out of a program-owned vault. Outside transfers into a vault are allowed.
- **Ledger model.** The ledger is read off each step's entry and exit states by account key; the world starts with no shares (`hw0`); ledger positions at the start are world positions of that market (`hL0`).

There is no bytecode-level proof. lean-svm's `--certify` checks the compilation steps; those checks are not an audit of the market's rules.

## License

Apache License 2.0. See `LICENSE` and `NOTICE`.
