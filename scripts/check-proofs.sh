#!/usr/bin/env bash
# Build the proofs and print the axiom audit. Fails on any sorryAx.
set -euo pipefail
cd "$(dirname "$0")/.."
LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-1} lake build LoanrProofs
lake env lean LoanrProofs/Audit.lean | tee audit.txt
n=$(grep -c "depends on axioms\|does not depend" audit.txt)
if grep -q sorryAx audit.txt; then echo "FAIL: sorryAx found"; exit 1; fi
echo "OK: $n theorems, 0 sorryAx"
