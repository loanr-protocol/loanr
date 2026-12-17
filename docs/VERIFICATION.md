# Loanr verification

This page lists the verification checks in this repository, how to reproduce each one, and the result recorded for this release. All checks are local and reproducible from a clean checkout. The Lean 4 proofs are source level: they are about the program's own Lean code, not about the sBPF bytecode.

| Check | Command | Result |
|---|---|---|
| Certified sBPF build | `./build.sh` | `build/loanr.so`, 29,144 bytes, SHA-256 `e9df355e044673e8e33c58b80bab2859d8c38730b11fb3e041b1e21ecd973249`; two clean builds byte-identical |
| Source-level proofs and axioms | `./scripts/check-proofs.sh` | `OK: 389 theorems, 0 sorryAx` |
| Fresh kernel replay | `./scripts/replay-proofs.sh` | `leanchecker --fresh` accepted every `LoanrProofs` module; 389 theorems, 0 `sorryAx`; only `propext`, `Classical.choice`, `Quot.sound`; no `sorry`, `axiom`, `native_decide`, `implemented_by`, `extern` or `unsafe` in the sources |
| LiteSVM tests | `cd tests && ./run.sh` | 135 passed, 0 failed (includes 24 randomized differential seeds, 10,560 ops) |
| Local validator walk-through | `deploy/run-local.sh <work dir>` | see section 4 |
| sBPF binary and syscall audit | `python3 scripts/audit-binary.py` | size and SHA-256 match; 0 writable sections; 2 syscalls (`sol_invoke_signed_c`, `sol_get_clock_sysvar`) |
| On-chain bytes (after launch) | `python3 scripts/verify-onchain.py` | run after the mainnet deploy |

## 1. Fresh kernel replay

```bash
./scripts/replay-proofs.sh
```

`lake env leanchecker --fresh LoanrProofs` re-checks every declaration of every `LoanrProofs` module from scratch in a fresh environment with Lean's own kernel. The script then runs the axiom audit and a source scan. Recorded output: [proof-replay-output.txt](proof-replay-output.txt).

No second external kernel is reported here. The proofs are source level, not bytecode level.

## 2. Stateful and adversarial fuzzing

```bash
./build.sh
cd tests
cargo run --release --bin adversarial_fuzz            # 3000 sequences x 40 steps (default)
cargo run --release --bin adversarial_fuzz -- 5000 40 # more sequences
```

`tests/src/bin/adversarial_fuzz.rs` loads `build/loanr.so` in LiteSVM. Each sequence starts a fresh market with 4 users; each user first supplies one asset and borrows the other. Then 40 random steps run. The generator is a seeded xorshift PRNG, so the same arguments give the same steps every time.

Step kinds:

- honest operations: deposit, withdraw, borrow, repay, liquidate, time warp;
- price changes: price shocks, stale prices, future timestamps, wide confidence, zero or negative prices, wrong feed id, price account not owned by the Pyth receiver, truncated or partially verified price accounts;
- adversarial steps, which must all be rejected: withdraw or borrow on another user's position, missing owner signature, spoofed vault, wrong mint, spoofed vault authority, malformed instruction bytes, missing accounts, running InitMarket twice, liquidation misuse (same debt and collateral asset, or the target position as the liquidator position), deposit into another user's open position, deposit paid from another user's token account.

Two kinds of step are allowed by the program and are not counted as adversarial: an owner-signed withdraw that pays to another user's token account (the program does not restrict the payout token account owner), and an owner-signed withdraw or borrow with the two Pyth accounts in swapped order (each price account is checked by its feed id).

Invariants checked after every step, read straight from account bytes:

| | Invariant |
|---|---|
| I1 | tracked cash equals the SPL vault token balance, for SOL and USDC |
| I2 | a failed step changes no market, position, vault or user token account |
| I3 | supplier claims (position shares valued at the share price, rounded down) fit in supplier assets (cash + borrows - protocol reserve) |
| I4 | the sum of position shares equals the reserve's total shares, for both assets |
| I5 | supplier assets stay within the deposit cap (10,000 SOL, 1,000,000 USDC) |
| I6 | a vault balance falls only on a withdraw or borrow signed by the position owner |
| I7 | the sum of both vault balances and all user token balances is constant |
| I8 | every adversarial step is rejected |


## 3. sBPF binary and syscall audit

```bash
./build.sh
python3 scripts/audit-binary.py
```

The script checks the file size and SHA-256, the ELF header, sections, program headers, relocations, and decodes every call in `.text` (skipping 16-byte `lddw` instructions). Syscall hashes are murmur3-32 hashes of the syscall names. Recorded output: [binary-audit.txt](binary-audit.txt).

Summary of the recorded output:

- 29,144 bytes, SHA-256 `e9df355e044673e8e33c58b80bab2859d8c38730b11fb3e041b1e21ecd973249`;
- ELF64, DYN, machine BPF, sBPF version 3;
- sections: `.text` (executable, not writable) and `.shstrtab`; no `.data`, `.bss` or other writable allocated section;
- one `LOAD` segment, executable only, `memsz` equals `filesz` (no zero-filled globals);
- no relocations, no dynamic section;
- 2 syscall call sites, 2 distinct syscalls: `sol_invoke_signed_c` (token transfers through the token program) and `sol_get_clock_sysvar` (the clock for interest and price age);
- no `sol_alloc_free_` (no heap allocator), no indirect calls (`callx`).

This audit describes the compiled binary. It is not a proof of the bytecode.

## 4. Local validator walk-through

`deploy/run-local.sh` runs on `solana-test-validator` (Agave 4.3.0) with the mainnet feature set. Mainnet is only read: the feature set, the USDC mint and the Pyth SOL/USD and USDC/USD price accounts are copied into the local validator. It checks that `deploy/deploy.sh` refuses to run without its go flag, rehearses the full launch (deploy, market, live check, freeze, byte check) with a wallet funded with exactly the amount the script asks for, then walks through supply, borrow, repay, liquidation and withdraw. Recorded result: [local-lending-result.json](../deploy/local-lending-result.json).
