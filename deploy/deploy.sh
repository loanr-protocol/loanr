#!/usr/bin/env bash
# Loanr MAINNET launch: deploy the Lean-built program, create the market, run a tiny live
# deposit/withdraw check, then FREEZE the program (no upgrade authority, for ever) and check
# the on-chain bytes equal the build.
#
#   deploy/deploy.sh --confirm-mainnet            mainnet (refuses to run without this flag)
#   deploy/deploy.sh --rehearse-local <rpc-url>  same steps on a LOCAL test validator; needs
#                                                KEYS=<dir with program/market/sol-vault/usdc-vault.json>
#                                                DEPLOYER=<throwaway keypair> in the environment
# Options: --no-live-test  --no-freeze (freeze later by hand)  --rpc <mainnet rpc url>  --cu-price <micro-lamports>
#
# Mainnet pays from the deploy wallet 6VYbGJAt9i8uR7jFANViHzdvUEKx3WMdjjeaPphjX1eW.
# The script prints the SOL it needs and stops before sending anything if the wallet has less.
set -eu
R="$(cd "$(dirname "$0")/.." && pwd)"
TOOLS="$R/../lean-lock/tools/solana-release/bin"   # Agave CLI 4.3.0
SOL="$TOOLS/solana"; KG="$TOOLS/solana-keygen"
. "$R/brand.env"
SO="$R/build/$SLUG.so"
EXPECTED_SHA=e9df355e044673e8e33c58b80bab2859d8c38730b11fb3e041b1e21ecd973249   # the checked build (docs/VERIFICATION.md)
MAINNET_GENESIS=5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d
DEPLOYER_PUBKEY=6VYbGJAt9i8uR7jFANViHzdvUEKx3WMdjjeaPphjX1eW
LIVE_TEST_LAMPORTS=10000000        # 0.01 SOL in and straight back out
FEE_RESERVE=5000000                # 0.005 SOL for transaction and priority fees

MODE=""; U=https://api.mainnet-beta.solana.com; LIVE=1; FREEZE=1; CU=50000
while [ $# -gt 0 ]; do
  case "$1" in
    --confirm-mainnet) MODE=mainnet ;;
    --rehearse-local) MODE=local; U=$2; shift ;;
    --rpc) U=$2; shift ;;
    --cu-price) CU=$2; shift ;;
    --no-live-test) LIVE=0 ;;
    --no-freeze) FREEZE=0 ;;
    *) echo "unknown option $1"; exit 2 ;;
  esac; shift
done
[ -n "$MODE" ] || { echo "REFUSING: mainnet needs the explicit flag --confirm-mainnet (or use --rehearse-local <rpc>)"; exit 1; }

GEN=$("$SOL" -u "$U" genesis-hash)
if [ "$MODE" = mainnet ]; then
  [ "$GEN" = "$MAINNET_GENESIS" ] || { echo "not mainnet ($GEN)"; exit 1; }
  KEYS="$R/keys-mainnet"; DEPLOYER="$R/../lean-lock/keys-mainnet/deployer.json"
  [ "$("$KG" pubkey "$DEPLOYER")" = "$DEPLOYER_PUBKEY" ] || { echo "deployer key is not $DEPLOYER_PUBKEY"; exit 1; }
else
  [ "$GEN" != "$MAINNET_GENESIS" ] || { echo "REFUSING: --rehearse-local pointed at mainnet"; exit 1; }
  : "${KEYS:?set KEYS}"; : "${DEPLOYER:?set DEPLOYER}"
  case "$KEYS$DEPLOYER" in *keys-mainnet*) echo "REFUSING: local rehearsal must not use the mainnet keys"; exit 1 ;; esac
fi
for k in program market sol-vault usdc-vault; do [ -f "$KEYS/$k.json" ] || { echo "missing $KEYS/$k.json"; exit 1; }; done
ME=$("$KG" pubkey "$DEPLOYER"); ID=$("$KG" pubkey "$KEYS/program.json"); MARKET=$("$KG" pubkey "$KEYS/market.json")
OUT="$R/deploy/$MODE-result.json"; LOG="$R/deploy/$MODE-deploy.log"
exec > >(tee -a "$LOG") 2>&1

echo "== $MODE launch of $NAME, $(date -u +%FT%TZ)"
SHA=$(sha256sum "$SO" | cut -c1-64); SIZE=$(stat -c %s "$SO")
echo "program file $SO: $SIZE bytes, sha256 $SHA"
[ "$SHA" = "$EXPECTED_SHA" ] || { echo "build hash is not the checked one ($EXPECTED_SHA): rebuild with ./build.sh"; exit 1; }
echo "deployer $ME, program id $ID, market $MARKET, rpc $U"

rent() { "$SOL" -u "$U" rent "$1" --lamports | head -1 | awk '{print $(NF-1)}'; }
ALREADY=0
if "$SOL" -u "$U" program show "$ID" > /dev/null 2>&1; then
  echo "program $ID already exists:"; "$SOL" -u "$U" program show "$ID"
  "$SOL" -u "$U" program show "$ID" | grep -q "Authority: $ME" || { echo "and it is not ours to upgrade: stop"; exit 1; }
  ALREADY=1
fi
NEED=$FEE_RESERVE
# program data account (45-byte header + program) and the 36-byte program account. The upload buffer
# (37-byte header + program) is paid first and handed back inside the deploy, so it is not extra.
[ $ALREADY = 1 ] || NEED=$((NEED + $(rent $((SIZE + 45))) + $(rent 36)))
"$SOL" -u "$U" account "$MARKET" > /dev/null 2>&1 && MKT=1 || { MKT=0; NEED=$((NEED + $(rent 216) + 2 * $(rent 165))); }
[ $LIVE = 0 ] || NEED=$((NEED + LIVE_TEST_LAMPORTS + $(rent 128) + $(rent 165)))
BAL0=$("$SOL" -u "$U" balance "$ME" --lamports | cut -d' ' -f1)
echo "SOL needed now: $NEED lamports ($(echo "$NEED" | awk '{printf "%.6f", $1/1e9}') SOL); wallet has $BAL0 lamports"
[ "$BAL0" -ge "$NEED" ] || { echo "STOP: send at least $(echo "$NEED $BAL0" | awk '{printf "%.6f", ($1-$2)/1e9}') more SOL to $ME"; exit 1; }

if [ $ALREADY = 0 ]; then
  echo "== deploy (upgradeable for now; the deployer is the authority until the freeze)"
  [ -f "$KEYS/buffer.json" ] || (umask 077; "$KG" new --no-bip39-passphrase --silent -o "$KEYS/buffer.json" > /dev/null)
  echo "buffer $("$KG" pubkey "$KEYS/buffer.json") (if this step dies, run the same command again: it reuses the buffer)"
  "$SOL" -u "$U" --keypair "$DEPLOYER" program deploy "$SO" --program-id "$KEYS/program.json" \
    --buffer "$KEYS/buffer.json" --upgrade-authority "$DEPLOYER" --max-len "$SIZE" \
    --with-compute-unit-price "$CU" --max-sign-attempts 100 --use-rpc
fi
"$SOL" -u "$U" program show "$ID"

check_bytes() {
  "$SOL" -u "$U" program dump "$ID" "$R/deploy/$MODE-onchain.so" > /dev/null
  python3 -I -c "import hashlib,sys;a=open(sys.argv[1],'rb').read();b=open(sys.argv[2],'rb').read();ok=b[:len(a)]==a and b[len(a):].strip(b'\0')==b'';print('on-chain bytes equal the build:', ok, hashlib.sha256(b[:len(a)]).hexdigest());sys.exit(0 if ok else 1)" "$SO" "$R/deploy/$MODE-onchain.so"
}
echo "== on-chain bytes vs the build"; check_bytes

cd "$R"
if [ $MKT = 0 ]; then
  echo "== market: create the market account, both vaults and InitMarket in one transaction"
  CU_PRICE=$CU node deploy/market.mjs create "$U" "$DEPLOYER" "$KEYS" "$ID"
else
  echo "== market $MARKET already exists"
fi
CU_PRICE=$CU node deploy/market.mjs show "$U" "$KEYS" "$ID"

if [ $LIVE = 1 ]; then
  echo "== live check: deposit 0.01 SOL and withdraw it all"
  CU_PRICE=$CU node deploy/market.mjs livetest "$U" "$DEPLOYER" "$KEYS" "$ID" "$LIVE_TEST_LAMPORTS"
fi

if [ $FREEZE = 1 ]; then
  echo "== freeze: remove the upgrade authority for ever"
  "$SOL" -u "$U" --keypair "$DEPLOYER" program set-upgrade-authority "$ID" --upgrade-authority "$DEPLOYER" --final \
    --with-compute-unit-price "$CU" 2>/dev/null || \
  "$SOL" -u "$U" --keypair "$DEPLOYER" program set-upgrade-authority "$ID" --upgrade-authority "$DEPLOYER" --final
  "$SOL" -u "$U" program show "$ID"
  "$SOL" -u "$U" program show "$ID" | grep -q "Authority: none" || { echo "FREEZE NOT CONFIRMED"; exit 1; }
  echo "== an upgrade must now be refused:"
  if "$SOL" -u "$U" --keypair "$DEPLOYER" program deploy "$SO" --program-id "$ID" --upgrade-authority "$DEPLOYER" > /dev/null 2>&1; then
    echo "UPGRADE WAS ACCEPTED: NOT FROZEN"; exit 1
  else echo "refused, good"; fi
  echo "== on-chain bytes vs the build, after the freeze"; check_bytes
fi

BAL1=$("$SOL" -u "$U" balance "$ME" --lamports | cut -d' ' -f1)
AUTH=$("$SOL" -u "$U" program show "$ID" | sed -n 's/^Authority: //p')
python3 -I -c "import json,sys;a=sys.argv;json.dump({'mode':a[1],'name':a[2],'programId':a[3],'market':a[4],'deployer':a[5],'sha256':a[6],'size':int(a[7]),'upgradeAuthority':a[8],'balanceBefore':int(a[9]),'balanceAfter':int(a[10]),'spentLamports':int(a[9])-int(a[10])},open(a[11],'w'),indent=2)" \
  "$MODE" "$NAME" "$ID" "$MARKET" "$ME" "$SHA" "$SIZE" "$AUTH" "$BAL0" "$BAL1" "$OUT"
echo "== done: spent $((BAL0 - BAL1)) lamports. Result: $OUT"
