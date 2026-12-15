#!/usr/bin/env bash
# A single low-priority compiler via interval-run.py. Each interval has
# independent packed certificates and a separate head/tail join.
set -eu
cd "$(dirname "$0")/.."
source scripts/env.sh
export LEAN_NUM_THREADS=1
check_interval() {
    local lo=$1 hi=$2
    python3 scripts/interval-run.py lift --lo "$lo" --hi "$hi"
    if test -s "build/JSP300/SieveHeads${lo}.olean"; then
        python3 scripts/interval-run.py partition --lo "$lo" --hi "$hi"
    fi
}
check_interval 64 128
check_interval 128 257
for ((lo=300; lo<4096; lo+=100)); do
    hi=$((lo+100))
    if ((hi>4096)); then hi=4096; fi
    check_interval "$lo" "$hi"
done
