#!/bin/bash
set -e
f=google-deepmind/formal-conjectures/44b2fec0f6569f6c28d3f21218df1d903f960496
a=TheJustinSunPrize/awards/f6ef7124a8569d2549c2614c6cf64e8da9b32d5e
o=openai/math/d8a83e95f2784780115951f4e26343f0de305676
p=$o/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026
get(){ curl -fsSL --max-time 60 --retry 2 "https://raw.githubusercontent.com/$1" -o "$2"; }
get "$f/FormalConjectures/ErdosProblems/364.lean" reference/364.lean
get "$f/FormalConjecturesForMathlib/Data/Nat/Full.lean" reference/Full.lean
get "$a/CONTRIBUTING.md" reference/CONTRIBUTING.md
get "$p/verification/computations/README.md" reference/computations.md
for t in pairs.tsv primes.json pairs-raw.txt verify_table.py; do get "$p/verification/computations/verify/$t" "certificates/$t"; done
get "$p/build/main.tex" reference/emw.tex
get "$o/lean/docs/385.md" reference/385.md
get "$o/LICENSE" reference/OAI-LICENSE
get "$a/problems/catalog-0201-0300.md" reference/catalog.md
for t in lean-toolchain lake-manifest.json; do get "$f/$t" reference/fc-$t; get "$o/lean/$t" reference/oai-$t; done
