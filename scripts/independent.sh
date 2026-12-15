#!/usr/bin/env bash
# Requires only the pinned toolchain and local Lake package cache.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS=1
mkdir -p logs
out="${JSP300_OUTPUT:-build/independent}"
if [[ "$out" != build/* ]]; then echo 'Output must be under build/' >&2; exit 1; fi
if [[ ! -f relative/Solution.lean ]]; then echo 'Solution source missing' >&2; exit 1; fi
lean --version
python3 scripts/verify-source.py Solution
(cd certificates && shasum -a 256 -c SHA256SUMS && python3 verify_table.py)
if [[ $(uname) == Darwin ]]; then timer=(/usr/bin/time -l); else timer=(/usr/bin/time -v); fi
"${timer[@]}" python3 scripts/source-build.py Solution --output "$out" 2>&1 | tee logs/independent.log
python3 scripts/verify-source.py Solution --compiled --output "$out" | tee logs/independent-check.log
export LEAN_PATH="$PWD/$out"
for lib in .lake/packages/*/.lake/build/lib/lean; do
    if [[ -d "$lib" ]]; then export LEAN_PATH="$LEAN_PATH:$PWD/$lib"; fi
done
export LEAN_PATH="$LEAN_PATH:$(lean --print-prefix)/lib/lean"
nice -n 15 lean -j1 tests/Statement.lean 2>&1 | tee logs/statement.log
python3 scripts/check-statement.py logs/statement.log
