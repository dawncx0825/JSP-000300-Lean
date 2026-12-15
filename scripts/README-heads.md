# Reproducing the square-center and interval-head proofs

All commands below run from the repository root in Bash on macOS or Linux. Use a fresh checkout for a clean replay. The drivers use Python 3.9 or later, the standard library, POSIX file locks and the Lean toolchain pinned by `lean-toolchain`. The project pins mathlib in `lakefile.toml`. The Python code proposes integers and partitions. Lean proves coverage and checks the arithmetic by kernel reduction.

## Scope of the results

| Module | Theorem | Conclusion |
|---|---|---|
| `JSP300.SieveSquareChunk20` | `Erdos364.Sieve.Square.Complete.squares` | `Score.FrameEstimate → NoSquare` |
| `JSP300.SieveHead257` | `Erdos364.Sieve.Approx.Band.Head257.checked` | `GenericHead 257 131072` |
| `JSP300.SieveHeadsL` | `Erdos364.Sieve.Approx.Band.HeadsL.checked` | For squarefree `L ≤ b < U`, `GenericHead b (threshold b)` |

Here `L` in a module or theorem name stands for the numeral at the lower endpoint. The interval pairs are [64,128), [128,257), [258,270), [270,300), [300,400), then successive hundreds through [3900,4000), and finally [4000,4096). The last numeral is always exclusive. The single value 257 has a separate cutoff.

For a triple with center n and representations n = a²b³ and n+1 = c²d³, `GenericHead b T` requires the bound n+1 ≤ `Mid.limit b` and excludes d ≤ T. The complementary d > T case and the analytic estimates require separate proofs. The square-center theorem uses the other partition described below. See [SIEVE.md](../SIEVE.md) for the mathematical identities.

## Generate and compare the sources

The following setup makes subsequent commands stop at an error. Run one replay driver at a time.

```bash
set -euo pipefail
mkdir -p logs
export LEAN_NUM_THREADS=1
lean --version
python3 --version
```

The square and interval drivers create missing generated sources. When a source already exists they compare it against the emitter and stop at a difference. For the earlier emitters that print a single source, use the following helper to apply the same check.

```bash
emit_checked_source() {
  local target="$1" tmp
  shift
  tmp=$(mktemp logs/sieveHeadsSource.XXXXXXXX)
  "$@" > "$tmp"
  if test -e "$target"
  then
    cmp "$tmp" "$target"
    rm "$tmp"
  else
    mv "$tmp" "$target"
  fi
}

emit_checked_source JSP300/SieveApproxUnit.lean python3 scripts/sieve_unit.py
emit_checked_source JSP300/SieveApproxExceptions.lean python3 scripts/sieve_exceptions.py
emit_checked_source JSP300/SieveHead257.lean python3 scripts/sieve_generic.py \
  --rows 32768 --width 256 --name Head257
emit_checked_source JSP300/SieveHeads258.lean python3 scripts/sieve_heads.py
```

The remaining input modules, including SieveSquareFilter, SieveSquareBlocks, SieveThreshold, SieveApproxMasks and SieveApproxCompact, are Lean sources in the repository. They are compiled as ordinary dependencies. The generation commands for the certificates themselves are

```bash
python3 scripts/sieve_partition.py audit 2816
python3 scripts/sieve_run.py --generate-only
python3 scripts/sieve_heads_run.py 270 300 --generate-only
python3 scripts/sieve_heads_all.py --generate-only
python3 scripts/sieve_heads_low.py --generate-only
```

The square partition has 1936 cross checks, 194 tail lots, 64656 lanes and 2162143 tail inputs. It emits 21 successive modules, SieveSquareChunk00 through SieveSquareChunk20. The first module imports the algebraic prerequisites and each later module imports its predecessor. The complete plan and source hashes are in `logs/sieveSquarePlan.json`. The threshold is 2816, each group of rows in a residue class has width 16, and the tail partition uses an effort parameter of 14000. The `audit` command is a numerical diagnostic. Only the compiled theorems certify the partition.

The interval generators use the exact integer threshold

    24 * (Nat.nthRoot 5 (Mid.limit b - 1) / 24 + 1)

and the exact step size 4, 8, 12 or 24 for the progression of d. Each data word accounts for at most 256 rows, and each proof group for at most 2048. The special rows at (b,d) = (430,1) and (1022,57) use `SieveApproxExceptions`, which checks the prime divisors 151 and 75659 of n−1. The ordinary blocks on both sides of each special index are joined with the same interval lemma.

## Prepare the direct replay

Lake can build individual targets from the generated sources, for example `lake build JSP300.SieveHeads258`. The resumable drivers below use a separate `build/JSP300` directory. The following setup assumes that this directory does not yet exist. On an uninterrupted resume keep the existing build tree and restore the environment only.

```bash
lake exe cache get
lake build JSP300.SieveSquareBlocks JSP300.SieveSquareFilter \
  JSP300.SieveThreshold JSP300.SieveApproxCompact JSP300.SieveApproxExceptions
mkdir -p build
test ! -e build/JSP300
cp -R .lake/build/lib/lean/JSP300 build/JSP300
export CACHE_ROOT="$PWD/.lake/packages"
source scripts/env.sh
export LEAN_NUM_THREADS=1
```

The `CACHE_ROOT` override points to the mathlib packages of this checkout. No neighboring checkout is needed. If the pinned compiler or the mathematical prerequisites change, repeat the setup in a fresh build tree. A matching digest for a direct dependency cannot certify an unrebuilt transitive dependency.

## Serial verification

The square run and the interval runs may be separated. All direct Lean invocations below use `-j1`. The Python replay drivers set niceness to at least 15 on startup. They impose no time-based acceptance criterion.

```bash
python3 scripts/sieve_run.py >> logs/sieveSquareRun.log 2>&1

nice -n 15 lean -j1 -o build/JSP300/SieveHead257.olean \
  JSP300/SieveHead257.lean > logs/sieveHead257.log 2>&1
nice -n 15 lean -j1 -o build/JSP300/SieveHeads258.olean \
  JSP300/SieveHeads258.lean > logs/sieveHeads258.log 2>&1
python3 scripts/sieve_heads_run.py 270 300 >> logs/sieveHeadsEarly.log 2>&1
python3 scripts/sieve_heads_all.py >> logs/sieveHeadsAll.log 2>&1
python3 scripts/sieve_heads_low.py >> logs/sieveHeadsLow.log 2>&1
```

For a smaller replay use `python3 scripts/sieve_run.py --through 8` for the square head through Chunk08, or `python3 scripts/sieve_heads_all.py --start 300 --stop 400` for the first hundred. The stop number for `--through` is inclusive. The stop number for interval groups is exclusive. The low driver accepts `--after PID` to wait for a local upper-interval driver before starting. Sequential commands do not need this flag.

The upper driver assigns a stride of 10 to groups beginning below 600, 20 from 600, 25 from 1800 and 50 from 3000. The low driver uses strides 4 and 6. A stride is the number of consecutive b values per `Part` file, with the last file shortened to meet the upper endpoint. The merged module imports every required file and dispatches by b. To replay a single group directly, preserve its stride. For example `python3 scripts/sieve_heads_run.py 600 700 --stride 20`.

## Audit and recovery

Read the final theorem's `#print axioms` output in the matching log. The expected dependencies for these theorems are `propext`, `Classical.choice` and `Quot.sound`. Check both the command status and the audit. A partial log, generated file or count of proposed witnesses is insufficient.

```bash
grep 'depends on axioms' logs/sieveSquareChunk08.log logs/sieveSquareChunk20.log
grep 'depends on axioms' logs/sieveHead257.log logs/sieveHeads258.log
grep '^checked ' logs/sieveHeadsAll.log logs/sieveHeadsLow.log
nice -n 15 python3 scripts/sieve_heads_audit.py
```

After the complete replay the final audit line should report 2452 squarefree values of b and 15753579 progression positions. The read-only Python audit compares square module hashes against the original plan and checks the entire square chain, recorded interval digests, exit codes and expected theorem names. It also counts the squarefree b values and checks their d cutoffs using fifth powers. Its four numeric columns give the lower endpoint, exclusive upper endpoint, number of squarefree values and number of progression rows. To audit a partial upper run through b = 899 without the low groups, use `python3 scripts/sieve_heads_audit.py --upper-stop 900 --skip-low`. The early [257,300) modules were first compiled manually. For modules in this range without JSON records, the audit checks the log and existence of a nonempty object only, alongside the source counts for b ≥ 258. It cannot attest to the contents of an unrecorded object. Run a clean Lean replay for independent verification.

To inspect every final interface from the direct replay without importing the entire computation into one process, run the following after the relevant modules have succeeded.

```bash
audit_head_module() {
  local module="$1" theorem="$2" log
  log="logs/sieveAudit-${module}.log"
  printf 'import JSP300.%s\n#check %s\n#print axioms %s\n' \
    "$module" "$theorem" "$theorem" > build/SieveHeadsAudit.lean
  nice -n 15 lean -j1 build/SieveHeadsAudit.lean > "$log" 2>&1
  grep -F "'$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" "$log"
}

audit_head_module SieveSquareChunk20 Erdos364.Sieve.Square.Complete.squares
audit_head_module SieveHead257 Erdos364.Sieve.Approx.Band.Head257.checked
for low in 64 128 258 270 $(python3 -c 'print(*range(300,4001,100))')
do
  audit_head_module "SieveHeads$low" "Erdos364.Sieve.Approx.Band.Heads$low.checked"
done
```

For an independent Lake replay of a named target, start in a fresh shell at the repository root with its pinned toolchain. For example, run `lake build JSP300.SieveHeads258` followed by `lake env leanchecker -v JSP300.SieveHeads258`. This reads Lake's build artifacts. The direct drivers above have their own output directory. In the direct replay environment use `nice -n 15 leanchecker -v JSP300.SieveHeads258` to check the corresponding object. Specify the module explicitly. In the pinned version, invoking leanchecker without a target, even with `--help`, infers the name `Jsp300` from the manifest and misses `JSP300`.

To resume an interrupted run, restore the `CACHE_ROOT` and `LEAN_PATH` setup and repeat the same driver command. Each per-module JSON record stores the outcome and the digest of the compiled object on success. The square driver checks the entire predecessor chain. The interval driver checks the source, compiler version, direct dependencies and output digest. An absent or failed record requires recompilation. A changed generated source triggers an error before reuse. Compare the emitter with that source in a fresh checkout before replacing either one. The two manually compiled early modules have no automatic resume records and can be checked again with their direct commands.

A failed interval group is marked `incomplete` in the upper-driver log. Later groups may still run, and the driver returns failure at the end if any group failed. Inspect the relevant `logs/sieveHeads*Part.log` or final group log. After correcting the failure, repeat the group using the matching endpoints and stride. For the square driver, inspect `logs/sieveSquareChunkNN.log`. Previous module logs may be retained as `.previous.log`. A lock error indicates a concurrent replay of that family. Wait for the current process to exit before resuming. A stale lock filename alone does not hold a POSIX file lock.
