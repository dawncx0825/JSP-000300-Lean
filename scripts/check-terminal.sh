#!/usr/bin/env bash
# Development build. The complete independent build uses scripts/independent.sh.
set -euo pipefail
cd "$(dirname "$0")/.."
source scripts/env.sh
export LEAN_NUM_THREADS=1
export LEAN_PATH="$PWD/relative/build:${BEAL_LIB:-$PWD/build/standalone}:$LEAN_PATH"
python3 scripts/close_intervals.py
nice -n 15 lean -j1 -R relative -o relative/build/Solution.olean relative/Solution.lean 2>&1 | tee logs/Solution.log
nice -n 15 lean -j1 tests/Statement.lean 2>&1 | tee logs/statement-live.log
python3 scripts/check-statement.py logs/statement-live.log
nice -n 15 leanchecker -v Solution Reduce64 CompleteIntervals JSP300.PartitionForms32 2>&1 | tee logs/terminal-replay.log
nice -n 15 python3 scripts/verify-source.py Solution | tee logs/solution-source.log
