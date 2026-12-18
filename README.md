<p align="center">
  <a href="https://loanr.xyz"><img src="docs/images/banner.jpg" alt="loanr: be a loanr. SOL and USDC lending on Solana, proven in Lean 4" width="100%"></a>
</p>

<p align="center">
  <a href="https://loanr.xyz"><b>loanr.xyz</b></a> &nbsp;&middot;&nbsp;
  <a href="https://loanr.xyz/app/">App</a> &nbsp;&middot;&nbsp;
  <a href="https://loanr.xyz/docs/">Docs</a> &nbsp;&middot;&nbsp;
  <a href="https://loanr.xyz/security/">Security</a> &nbsp;&middot;&nbsp;
  <a href="https://loanr.xyz/risks/">Risks</a> &nbsp;&middot;&nbsp;
  <a href="https://x.com/useloanr">@useloanr</a>
</p>

<p align="center">
  <a href="https://github.com/loanr-protocol/loanr/actions/workflows/verify.yml"><img alt="verify" src="https://github.com/loanr-protocol/loanr/actions/workflows/verify.yml/badge.svg"></a>
  <img alt="theorems" src="https://img.shields.io/badge/theorems-389-244AFF">
  <img alt="sorry" src="https://img.shields.io/badge/sorry-0-244AFF">
  <img alt="tests" src="https://img.shields.io/badge/LiteSVM_tests-135_passed-244AFF">
  <img alt="license" src="https://img.shields.io/badge/license-Apache--2.0-070B1F">
</p>

# loanr

**One SOL and USDC lending market on Solana.** Supply to earn, borrow against what you supply, repay any time, and liquidate loans that cross their line. The program is written in Lean 4 and compiled to sBPF. Every limit and rate is a constant in the code, prices come from Pyth, there is no admin key and no pause switch, and the upgrade key is removed at launch.

The repository holds **389 machine-checked theorems** about the program's own code, ending in one run-level solvency theorem, plus 135 tests on the compiled binary.

## Status

| | |
|---|---|
| Mainnet program | **Live.** [`3r1UhB9X1UptGmX7vbVLw4MovTGEixGwfT8aqSqxuRbo`](https://solscan.io/account/3r1UhB9X1UptGmX7vbVLw4MovTGEixGwfT8aqSqxuRbo) |
| Market account | [`BQtWMg3yi3JGe9LdVVZ6WbA6AY6B6GHkPKxpZ1V9YVSH`](https://solscan.io/account/BQtWMg3yi3JGe9LdVVZ6WbA6AY6B6GHkPKxpZ1V9YVSH) |
| Build `build/loanr.so` | 29,144 bytes, SHA-256 `e9df355e044673e8e33c58b80bab2859d8c38730b11fb3e041b1e21ecd973249` |
| Build, trailing zeros removed | 29,129 bytes, SHA-256 `2535fa06a1dfeaaa8899098cc92e9184ee69cbdc6b9ef038893747e8d3f3fdd1` |
| Proofs | 389 theorems, 0 `sorryAx`; only `propext`, `Classical.choice`, `Quot.sound` |
| Top theorem | `Loanr.Proofs.Final.loanr_solvency_final` |
| Upgrade authority | **None (frozen).** On-chain bytes match the build above; check it live on [loanr.xyz/security](https://loanr.xyz/security/) |
| Third-party audit | None yet |
| Token | $LOANR, a meme token with no claim on the market. Contract posted on loanr.xyz and @useloanr at launch |

## How it works

```mermaid
flowchart LR
    S["Suppliers"] -- "Deposit / Withdraw" --> P
    B["Borrowers"] -- "Borrow / Repay" --> P
    L["Liquidators"] -- "Liquidate past the line" --> P
    P{{"loanr program<br/>no admin key, frozen"}}
    O[("Pyth<br/>SOL/USD, USDC/USD")] -- "price, max 60 s old,<br/>conf under 2%" --> P
    P --- V1[("SOL vault<br/>cap 10,000 SOL")]
    P --- V2[("USDC vault<br/>cap 1,000,000 USDC")]
```

1. **Supply.** Deposit SOL or USDC into its pool and receive supply shares. Shares grow as borrowers pay interest. Withdraw burns shares for what they are worth, if the pool has the cash.
2. **Borrow.** Borrow the other asset against what you supply, up to 70% of SOL's value or 80% of USDC's. Collateral is priced at Pyth price minus confidence and debt at price plus confidence.
3. **Repay.** Anyone can repay any position, any amount, any time. Repay needs no price, so it always works.
4. **Liquidate.** When debt passes 78% of SOL collateral (85% of USDC), any wallet can repay up to 50% of the debt and receive that value of collateral plus 5% (SOL) or 4% (USDC), as supply shares.

Try it with live Pyth prices in the [loan lab](https://loanr.xyz/#lab).

## Parameters

All constants live in [`Loanr/Params.lean`](Loanr/Params.lean). No instruction writes any of them.

| Parameter | SOL | USDC |
|---|---|---|
| Borrow limit (loan to value) | 70% | 80% |
| Liquidation threshold | 78% | 85% |
| Liquidation bonus | 5% | 4% |
| Most of a debt repaid per liquidation | 50% | 50% |
| Deposit cap | 10,000 SOL | 1,000,000 USDC |
| Borrow rate: base, at 80% target, at 100% | 1%, 10%, 50% | 1%, 10%, 50% |
| Share of interest kept as reserve | 10% | 10% |
| Price refused if | older than 60 s, or confidence wider than 2% | same |

<p align="center"><img src="docs/images/rate-curve.svg" alt="loanr borrow and supply APR by utilization" width="88%"></p>

```text
util      = borrows / (cash + borrows - protocolReserve)
rate(u)   = 1% + u * 9% / 80%                  for u <= 80%
          = 10% + (u - 80%) * 40% / 20%        above
supplyAPR = rate * util * 0.9
health    = sum(collateral value * threshold) / debt value    (liquidatable below 1)
seized    = repaid * price_debt * (1 + bonus) / price_collateral
```

Six instructions: `InitMarket` (once), `Deposit`, `Withdraw`, `Borrow`, `Repay`, `Liquidate`. Account lists and data layouts are in the [docs](https://loanr.xyz/docs/#instructions).

## What is proven

All proofs are source level: they are about the program's own Lean code as compiled by Lean, not about the sBPF bytecode.

**`Final.loanr_solvency_final`**, in plain words: after InitMarket and any number of later instructions,

- the supply shares in all positions add up exactly to each pool's total shares, and positions outside the book hold none;
- the cash the market tracks is at most the real token balance of its vault, for SOL and for USDC;
- all suppliers' pro-rata claims fit inside supplier assets (cash + borrows - reserve);
- InitMarket leaves every counter at zero and the vaults empty, and cannot run twice.

Along the way:

- **Vault movement.** Every Deposit, Repay, Borrow, Withdraw and Liquidate moves the vault balance and the tracked cash by the same amount, tied to the signed instruction data (`VM*.lean`, `DataTie.lean`).
- **Shares.** Every instruction keeps position shares summing to the reserve's shares (`GlobalShares.lean`, `Gap3.lean`).
- **Gates.** Borrow stays within the borrow limit, withdraw stays within its bound, liquidation only runs on an unhealthy position, stale prices are rejected (`Gates.lean`, `Handler*.lean`).
- **Asset checks.** The asset byte is 0 or 1 on every successful instruction, proved from the program's checks (`Assets.lean`).

### Assumptions

The run-level result holds given these runtime and modeling facts, which are not proved here:

- **Memory layout.** Accounts sit at least 500 bytes apart in account memory, and the stack is below the accounts (the Solana input buffer layout).
- **Token program.** Calls to the token program behave like SPL Token.
- **Untouched accounts.** Accounts not passed to an instruction keep their bytes.
- **No outside debit.** Nothing outside the program moves tokens out of a program-owned vault. Outside transfers into a vault are allowed.
- **Ledger model.** The ledger is read off each step's entry and exit states by account key; the world starts with no shares (`hw0`); ledger positions at the start are world positions of that market (`hL0`).

### Not proven

- The bytecode. lean-svm's `--certify` checks the compilation steps; that is not a proof of the bytecode and not an audit of the market's rules.
- That Pyth prices are correct, that liquidations happen in time, or that the parameters are good economics.

## Security model

- **No admin key.** No account stores an admin and no instruction takes one. No instruction changes a parameter.
- **No pause switch.** Withdrawals cannot be stopped by anyone.
- **Frozen at launch.** `deploy/deploy.sh` deploys, creates the market, runs a live check and then removes the upgrade authority. [loanr.xyz/security](https://loanr.xyz/security/) reads the program's upgrade authority live from mainnet in the browser.
- **Vaults** are SPL token accounts owned by a program-derived address with no private key.
- **Oracle.** Pyth `PriceUpdateV2` accounts owned by the Pyth receiver, fully verified, exact feed ids, exponent -8, positive price, published within 60 s, confidence within 2% of price.
- **No third-party audit yet.** Read the [risks](https://loanr.xyz/risks/) before depositing. Report problems in an issue, or for anything that could put funds at risk, message [@useloanr](https://x.com/useloanr) first.

## Build and verify

Needs Lean 4.36.0 (`lean-toolchain`), through elan or a plain toolchain folder on `PATH`.

```bash
./build.sh                         # certified sBPF build
# expected: build/loanr.so, SHA-256 e9df355e044673e8e33c58b80bab2859d8c38730b11fb3e041b1e21ecd973249

./scripts/check-proofs.sh          # expected last line: OK: 389 theorems, 0 sorryAx
./scripts/replay-proofs.sh         # leanchecker --fresh, axiom audit, source scan
python3 scripts/audit-binary.py    # size, hash, sections, syscalls
cd tests && ./run.sh               # expected: 135 passed, 0 failed (needs Rust stable)
python3 scripts/verify-onchain.py  # after launch: live program bytes vs this build
```

The proof build peaks near 11 GB of memory in one file (`InitVaults.lean`). A fresh kernel replay takes about 27 minutes. Recorded outputs are in [`docs/`](docs/), and [`docs/VERIFICATION.md`](docs/VERIFICATION.md) explains every check, including the adversarial fuzzer and its eight invariants.

## Liquidation bot

[`keeper/`](keeper/) is an open liquidator. It scans every position every 12 seconds, checks health against the on-chain Pyth accounts, simulates, and liquidates positions below 1, keeping the bonus. Anyone can run it; it has no special permission.

```bash
cd keeper && npm install
KEEPER_KEYPAIR=./keeper.json node bot.mjs
```

## Repository

| Path | What |
|---|---|
| [`Loanr/`](Loanr/) | Program source in Lean 4: parameters, account layouts, Pyth checks, math, handlers, entrypoint |
| [`LoanrProofs/`](LoanrProofs/) | Source-level proofs about the program's own Lean code (`Audit.lean` prints the axioms) |
| [`scripts/`](scripts/) | Proof check, fresh kernel replay, binary audit, on-chain byte check, rename helper |
| [`tests/`](tests/) | Rust LiteSVM tests, reference model and adversarial fuzzer |
| [`keeper/`](keeper/) | Open liquidation bot and its TypeScript client library |
| [`deploy/`](deploy/) | Mainnet launch (deploy, create market, live check, freeze; refuses to run without an explicit go flag) and a local validator rehearsal |
| [`docs/`](docs/) | Verification guide, recorded outputs, images |
| `brand.env` | Project name, ticker and position seed; `scripts/apply-brand.sh` applies a rename |

## Links

- Website: [loanr.xyz](https://loanr.xyz)
- App: [loanr.xyz/app](https://loanr.xyz/app/)
- Docs: [loanr.xyz/docs](https://loanr.xyz/docs/)
- X: [@useloanr](https://x.com/useloanr)
- Brand kit: [loanr.xyz/brand](https://loanr.xyz/brand/)

## License

Apache License 2.0. See [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE).
