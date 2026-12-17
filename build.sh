#!/usr/bin/env bash
# Build the program to build/<slug>.so (slug from brand.env) with lean-svm's certified pipeline.
# Needs Lean 4.36.0 (lean-toolchain) on PATH, via elan or a plain toolchain folder.
# First run fetches and builds lean-svm (pinned in lake-manifest.json).
set -euo pipefail
cd "$(dirname "$0")"
. ./brand.env
lake build Loanr
mkdir -p build
lake exe lean-svm build Loanr.Program Loanr.Program.entrypoint -o "build/$SLUG.so" --certify \
  | grep -E 'Compiled|instructions|ELF|cert|refinement|output'
sha256sum "build/$SLUG.so"
