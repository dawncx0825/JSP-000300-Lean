#!/bin/bash
set -e
url=https://raw.githubusercontent.com/openai/math/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/verification/computations/verify
for file in record.cpp check.cpp run.py gcc.log clang.log log_check.py progression_constants.py; do
 curl -fsSL --retry 2 --max-time 30 "$url/$file" -o "reference/$file"
done
(cd reference && python3 log_check.py && python3 progression_constants.py)
