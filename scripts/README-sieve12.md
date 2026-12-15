# Reproducing the finite sieve down to 4096

Run the commands from the root of the JSP300 checkout on a POSIX system with
Python 3.9 or newer and Elan. The toolchain file selects Lean 4.34.1. The
Lake manifest pins mathlib. The Python generators use only the standard library
and files in this checkout.

## Regenerate the Lean sources

Use a clean checkout because the four commands overwrite their generated files.
The generated Lean sources are also included for direct checking.

```sh
python3 -B scripts/sieve14.py --generate
python3 -B scripts/sieve14blocks.py
python3 -B scripts/sieve13blocks.py
python3 -B scripts/sieve12blocks.py
git diff --exit-code -- 'JSP300/Sieve1[234]*.lean'
```

All file names in the table are relative to `JSP300/`.

| Generator | Generated Lean modules | Count |
|---|---|---:|
| `sieve14.py --generate` | `Sieve14Base`, `Sieve14Limits` | 2 |
| `sieve14blocks.py` | `Sieve14Run0` through `Sieve14Run9` | 10 |
| `sieve13blocks.py` | `Sieve13Run00` through `Sieve13Run15`, `Sieve13` | 17 |
| `sieve12blocks.py` | `Sieve12Run00` through `Sieve12Run15`, `Sieve12` | 17 |

The first generator reads `JSP300/Sieve15Limits.lean` for the logarithm proof
template. The second imports the band table from `scripts/sieve14.py`. The
other two generators write the proof blocks and their assembly theorems.
Keep the remaining Lean sources from the checkout, including the filters,
budget statements, analytic bounds, bridges and audits.

## Check from source

The isolated build below uses the repository's own mathlib cache and writes
project output only below `build/repro-sieve12`. Pick a fresh output directory
under `build/` for a complete replay. Repeating the command with the same
directory reuses checked modules when their source and dependency hashes match.
The build script runs Lean on one module at a time with `-j1`.

```sh
lake exe cache get
lake env python3 scripts/source-build.py \
  JSP300.Sieve14Audit JSP300.Sieve13Audit JSP300.Sieve12Audit \
  --output build/repro-sieve12
cat build/repro-sieve12/JSP300/Sieve1[234]Audit.log
```

The three targets together
visit 124 local modules in this revision. All are under `JSP300/`, and the
only external import root is Mathlib. The build order is saved in
`build/repro-sieve12/order.txt`. To list it without compiling, append
`--inventory` to the Python command.

The finite proof leaves use `decide +kernel`. Each `grids_ok` audit should
list only `propext` and `Quot.sound`. The cap and conditional theorems also
use `Classical.choice`. The cap statements still take analytic hypotheses.
In particular, `Erdos364.Sieve.cap12` uses `Three.Budget`, `Score.FrameEstimate`,
a powerful triple and its center representation to conclude `b < 2^12`.
The conditional theorems also require the remaining smaller cases.

## Optional integer diagnostics

These scans help locate residual cases before compiling the kernel proofs.
The Lean checker never consumes their output.

```sh
for i in 0 1 2 3 4 5 6 7 8 9; do
  python3 -B scripts/sieve14.py --scan "$i"
done
python3 -B scripts/sieve13.py --scan
python3 -B scripts/sieve12.py --scan
```

| Range for b | Candidate pairs | Result |
|---|---:|---|
| [16384, 32768) | 983,982 | Ten bands with no residual case |
| [8192, 16384) | 2,934,741 | One residual pair, `(20015, 8390)` |
| [4096, 8192) | 7,910,962 | The original filter leaves 14,739 pairs, all excluded by the first batch test |

The middle range uses residue classes modulo 36. Its residual center satisfies
`n + 1 = 3^13 * 148395509764387`. The Lucas certificate and divisibility
checks in `Sieve13Base.lean` exclude it. The last range uses residue classes
modulo 108 and applies the rebate for either `n ≡ 1` or `n ≡ −1` modulo 27.
The integer diagnostic includes a second batch fallback. Its count is zero,
so the Lean predicate only needs the first batch test.
