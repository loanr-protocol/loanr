# Builds the program from the repository root, into "$OUT" (Lean Verify, ghcr.io/midtermdev/lean-verify).
set -e
lake build Loanr && lake exe lean-svm build Loanr.Program Loanr.Program.entrypoint -o "$OUT" --certify
