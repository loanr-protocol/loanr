#!/usr/bin/env bash
# Apply brand.env (the one place the name lives) to the whole repository: file contents, the Lean
# module and folder names (Loanr/, LoanrProofs/, Loanr.lean ...) and build/<slug>.so.
# It swaps the previously applied values (kept in .brand-applied) for the new ones.
# Usage: edit brand.env, then ./scripts/apply-brand.sh, then rebuild and re-check:
#   rm -rf .lake/build && ./build.sh && ./scripts/check-proofs.sh && (cd tests && ./run.sh)
# The program bytes and their SHA-256 change with the name: update EXPECTED_SHA in deploy/deploy.sh,
# scripts/audit-binary.py, scripts/verify-onchain.py, .github/workflows/verify.yml and Dockerfile.repro.
set -euo pipefail
cd "$(dirname "$0")/.."
get() { sed -n "s/^$1=//p" "$2" | head -1; }
FILES=$(git ls-files 2>/dev/null | grep -vE '^(LICENSE|lean-toolchain|brand\.env|\.brand-applied)$' || true)
[ -n "$FILES" ] || { echo "run inside the git checkout"; exit 1; }
# order matters: the longest value first (the seed contains the slug)
for KEY in POSITION_SEED SITE X_HANDLE TICKER NAME SLUG; do
  old=$(get $KEY .brand-applied); new=$(get $KEY brand.env)
  [ -z "$old" ] || [ "$old" = "$new" ] && continue
  echo "$KEY: $old -> $new"
  for f in $FILES; do [ -f "$f" ] && grep -qF -- "$old" "$f" && OLD="$old" NEW="$new" perl -pi -e 's/\Q$ENV{OLD}\E/$ENV{NEW}/g' "$f"; done
done
# rename paths that carry the old name (deepest first)
oname=$(get NAME .brand-applied); nname=$(get NAME brand.env)
if [ "$oname" != "$nname" ]; then
  git ls-files | grep -F "$oname" | while read -r p; do
    np=$(printf '%s' "$p" | sed "s/$oname/$nname/g"); mkdir -p "$(dirname "$np")"; git mv -k "$p" "$np"
  done
  find . -depth -type d -name "*$oname*" -not -path './.git/*' -not -path './.lake/*' -empty -delete
  rm -rf .lake/build
fi
oslug=$(get SLUG .brand-applied); nslug=$(get SLUG brand.env)
[ "$oslug" != "$nslug" ] && [ -f "build/$oslug.so" ] && mv "build/$oslug.so" "build/$nslug.so"
cp brand.env .brand-applied
echo "done. Now rebuild and re-check (see the top of this script)."
