#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
mkdir -p logs
lake env lean --version | tee logs/version.log
(cd certificates && shasum -a 256 -c SHA256SUMS && python3 verify_table.py) | tee logs/data.log
shasum -a 256 JSP300/{Table,Branches,Rows,Boxes}.lean tests/Pilot.lean > logs/generated.sha256
python3 scripts/generate.py --pilot
python3 scripts/generate.py
python3 scripts/cones.py
python3 scripts/rows.py
python3 scripts/rectangle.py
shasum -a 256 -c logs/generated.sha256
if grep -Enw 'axiom|sorry|admit|native_decide|unsafe|extern|implemented_by' JSP300.lean JSP300/*.lean; then exit 1; fi
if [[ $(uname) == Darwin ]]; then timer=(/usr/bin/time -l); else timer=(/usr/bin/time -v); fi
"${timer[@]}" lake build JSP300 2>&1 | tee logs/build.log
lake env lean tests/Audit.lean 2>&1 | tee logs/axioms.log
python3 scripts/audit.py
lake env lean tests/Regression.lean 2>&1 | tee logs/regression.log
lake env leanchecker -v JSP300 2>&1 | tee logs/replay.log
