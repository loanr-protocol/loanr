# loanr liquidation bot (keeper)

This is an open liquidator for the loanr lending market on Solana mainnet (once deployed: program `3r1UhB9X1UptGmX7vbVLw4MovTGEixGwfT8aqSqxuRbo`, market `BQtWMg3yi3JGe9LdVVZ6WbA6AY6B6GHkPKxpZ1V9YVSH`).

## What it does

- Scans every position in the market every 12 seconds and computes its health from the on-chain Pyth SOL/USD and USDC/USD price accounts. Health below 1 means the position is liquidatable.
- When a position is liquidatable, it waits until both Pyth prices are at most 32 seconds old and the confidence is within 2%, reads the position again, and builds the liquidation.
- It repays up to 50% of the debt, capped by the funds the bot wallet holds. It simulates the transaction first, and if the simulation fails it retries with half the amount.
- Seized collateral goes to the bot's own loanr position as supply shares. The liquidation bonus is 5% on SOL collateral and 4% on USDC collateral, so the liquidator receives collateral worth 1.05 or 1.04 times the debt it repaid.
- It skips its own position, positions with no collateral left, and any asset the bot itself owes.
- If one RPC fails, it moves to the next one in the list.

Anyone can run a liquidator and earn the liquidation bonus. Liquidations are open to any wallet; the bot has no special permission.

## Setup

Needs Node.js 22.18 or newer (it loads the TypeScript client files directly).

```bash
git clone https://github.com/loanr-protocol/loanr.git
cd loanr/keeper
npm install
```

Create a Solana keypair file for the bot wallet (the standard JSON byte-array format, as written by `solana-keygen new`) and fund it with some SOL for fees and rent, plus SOL and/or USDC to repay debts with. Keep at least 0.015 SOL for fees and rent. The bot refuses to start if the keypair is the program's upgrade authority.

## Run

```bash
KEEPER_KEYPAIR=./keeper.json node bot.mjs     # or: npm start
./run.sh                                      # same, restarted if it exits
```

Each scan is written to `keeper.log`, and each liquidation signature is appended to `liquidations.txt`.

## Test

```bash
./build.sh            # from the repo root, builds build/loanr.so
cd keeper
node test_local.mjs   # or: npm test
```

The test runs the bot's health check, planning and liquidation instructions in LiteSVM against `build/loanr.so`. It covers both directions (USDC debt with SOL collateral, SOL debt with USDC collateral), a refused liquidation of a healthy position, and a refused liquidation with a stale price.

`node wire_check.mjs` simulates (does not send) liquidation instructions for one position on mainnet, to check the account wiring.

## Environment variables

| Variable | Default | What |
|---|---|---|
| `KEEPER_KEYPAIR` | `./keeper.json` next to `bot.mjs` | Bot wallet keypair file |
| `RPC_URLS` | publicnode, pocket and mainnet-beta public RPCs | Comma-separated RPC URLs, tried in order |
| `GPA_RPC_URLS` | pocket and mainnet-beta public RPCs | RPCs used for `getProgramAccounts` (position listing) |
| `KEEPER_DIR` | the `keeper/` folder | Where `keeper.log` and `liquidations.txt` are written |
| `KEEPER_LOG` | `KEEPER_DIR/keeper.log` | Log file |
| `KEEPER_OUT` | `keeper.out` | `run.sh` output file |
| `SCAN_MS` | `12000` | Time between scans, in milliseconds |
| `PYTH_PROXY_URL` | empty (off) | Optional second price read, only written to the log; set it empty to turn it off |
| `PROGRAM_SO` | `../build/loanr.so` | Program binary used by `test_local.mjs` |

## Files

| File | What |
|---|---|
| `bot.mjs` | Main loop: scan, health check, liquidation |
| `core.mjs` | Health math, liquidation planning, instruction building |
| `run.sh` | Restart loop around `bot.mjs` |
| `test_local.mjs` | LiteSVM tests |
| `wire_check.mjs` | Mainnet simulation of the liquidation accounts |
| `lib/` | Client code: instruction builders, account readers, LiteSVM test setup |

## License

Apache License 2.0, same as the rest of the repo.
