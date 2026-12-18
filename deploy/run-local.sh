#!/usr/bin/env bash
# Local rehearsal and lending tests on solana-test-validator (Agave 4.3.0). No mainnet transactions:
# mainnet is only READ (feature set, USDC mint, Pyth SOL/USD and USDC/USD price accounts).
#   deploy/run-local.sh <work dir>      (the work dir gets the ledgers and throwaway keys; delete it after)
# 1. deploy.sh refuses without --confirm-mainnet
# 2. rehearsal: the real deploy.sh steps against a local validator with the mainnet feature set,
#    first with an empty wallet (must stop and name the SOL it needs), then funded with exactly that
# 3. lending walk-through (deploy/local-lending-test.mjs) with real and adjusted Pyth accounts
set -eu
R="$(cd "$(dirname "$0")/.." && pwd)"; W=$1; mkdir -p "$W"
TOOLS="$R/../lean-lock/tools/solana-release/bin"; SOL="$TOOLS/solana"; KG="$TOOLS/solana-keygen"; TV="$TOOLS/solana-test-validator"
. "$R/brand.env"; SO="$R/build/$SLUG.so"
PORT=28999; U=http://127.0.0.1:$PORT
USDC=EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v; PSOL=7UVimffxr9ow1uXYxsr4LHAcV58mLzhmwaeKvJ1pjLiE; PUSDC=Dpw1EAVrSB1ibxiDQyTAW6Zip3J4Btk2x4SgApQCeFbX
newkey() { [ -f "$1" ] || (umask 077; "$KG" new --no-bip39-passphrase --silent -o "$1" > /dev/null); "$KG" pubkey "$1"; }
VPID=""
start_validator() { # args: ledger, extra args...
  local led=$1; shift
  "$TV" --reset --quiet --ledger "$led" --rpc-port $PORT --faucet-port 29900 --gossip-port 28990 --dynamic-port-range 29001-29030 \
    --clone-feature-set --url mainnet-beta "$@" > "$led.out" 2>&1 &
  VPID=$!
  for i in $(seq 1 120); do "$SOL" -u $U cluster-version > /dev/null 2>&1 && break; sleep 1; done
  "$SOL" -u $U cluster-version > /dev/null 2>&1 || { echo "validator did not start"; tail -20 "$led.out"; exit 1; }
  echo "validator up (pid $VPID), genesis $("$SOL" -u $U genesis-hash)"
}
stop_validator() { [ -n "$VPID" ] && kill "$VPID" 2>/dev/null; wait "$VPID" 2>/dev/null || true; VPID=""; }
trap stop_validator EXIT

echo "== 1. mainnet script refuses without the go flag"
if "$R/deploy/deploy.sh" > "$W/refuse.txt" 2>&1; then echo "FAIL: it ran"; exit 1; else echo "PASS: $(tail -1 "$W/refuse.txt")"; fi

echo "== 2. deploy rehearsal on a local validator (mainnet feature set, real USDC mint and Pyth accounts cloned)"
K="$W/keys-rehearsal"; mkdir -p "$K"; chmod 700 "$K"
for k in program market sol-vault usdc-vault deployer bank; do newkey "$K/$k.json" > /dev/null; done
rm -f "$K/buffer.json"
start_validator "$W/ledger1" --clone $USDC --clone $PSOL --clone $PUSDC
"$SOL" -u $U airdrop 10 "$($KG pubkey "$K/bank.json")" > /dev/null
rm -f "$R/deploy/local-result.json" "$R/deploy/local-deploy.log"
if KEYS="$K" DEPLOYER="$K/deployer.json" "$R/deploy/deploy.sh" --rehearse-local $U > "$W/empty-wallet.txt" 2>&1; then echo "FAIL: ran with an empty wallet"; exit 1; fi
grep "SOL needed now\|STOP" "$W/empty-wallet.txt"
NEED=$(sed -n 's/^SOL needed now: \([0-9]*\) lamports.*/\1/p' "$W/empty-wallet.txt")
[ -n "$NEED" ] || { cat "$W/empty-wallet.txt"; exit 1; }
"$SOL" -u $U --keypair "$K/bank.json" transfer --allow-unfunded-recipient "$($KG pubkey "$K/deployer.json")" "$(echo "$NEED" | awk '{printf "%.9f", $1/1e9}')" > /dev/null
echo "deployer funded with exactly $NEED lamports; running the launch steps"
KEYS="$K" DEPLOYER="$K/deployer.json" "$R/deploy/deploy.sh" --rehearse-local $U
stop_validator

echo "== 3. lending walk-through"
K3="$W/keys-lending"; mkdir -p "$K3" "$W/dump" "$W/acc"; chmod 700 "$K3"
PID3=$(newkey "$K3/program.json"); AUTH3=$(newkey "$K3/authority.json"); MA=$(newkey "$K3/usdc-mint-authority.json")
FS=$(newkey "$K3/fresh-sol.json"); FU=$(newkey "$K3/fresh-usdc.json"); SS=$(newkey "$K3/stale-sol.json"); CS=$(newkey "$K3/crash-sol.json")
for a in $USDC $PSOL $PUSDC; do "$SOL" -um account $a --output json -o "$W/dump/$a.json" > /dev/null; done
python3 -I "$R/deploy/prep_accounts.py" "$W/dump" "$W/acc" "$PID3" "$MA" "$K3/usdc-mint-authority.json" "$FS" "$FU" "$SS" "$CS" > /dev/null
start_validator "$W/ledger2" --upgradeable-program "$PID3" "$SO" "$AUTH3" --clone $PSOL --clone $PUSDC \
  --account $USDC "$W/acc/usdc-mint.json" --account "$FS" "$W/acc/fresh-sol.json" --account "$FU" "$W/acc/fresh-usdc.json" \
  --account "$SS" "$W/acc/stale-sol.json" --account "$CS" "$W/acc/crash-sol.json"
cd "$R" && node deploy/local-lending-test.mjs $U "$W/acc/accounts.json" "$R/deploy/local-lending-result.json"
