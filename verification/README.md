# Independent source rebuild

**Passed on 16 December 2026**, checking [proof commit d1344db5b7ea267daa381975388b9969ba17aa5e](https://github.com/dawncx0825/JSP-000300-Lean/commit/d1344db5b7ea267daa381975388b9969ba17aa5e) on macOS arm64 with Lean 4.34.1. This was a second local build by the submitting project. External review remains separate.

## Scope and provenance

The [closure](independent-check.log) contains 1,553 modules, 817 local and 736 from OpenAI, totaling 136,835,208 bytes of Lean source. The proof entry [Solution.lean](../relative/Solution.lean) is 329 bytes. All 1,820 entries in that commit's SOURCE-SHA256SUMS matched in a fresh public clone. The nine [package revisions](packages.tsv) agreed with the manifest.

The first development check used cached upstream modules. For this rebuild we started with empty proof output directories, Lean and the local pinned mathlib package cache. The source builder set its own Lean search path. It rebuilt the vendored OAI modules and local proof modules in separate batches, allowing overlapping dependencies to be shared within this rebuild. There was no import of the development proof objects. Each receipt contains the source key and the compiled object hash. The key includes toolchain version, manifest, build script, source and transitive project inputs.

The analytic, finite and square-center batches were joined using the checked outputs. The final run in the public clone used `JSP300_OUTPUT=build/clean-join bash scripts/independent.sh`. It revalidated the 1,550 previously built dependencies, compiled CompleteIntervals, Reduce64 and Solution, checked all 1,553 receipts and elaborated tests/Statement.lean. The first inventory line in [the log](final.log) is source-only. The subsequent compiled check reports True. The final command's timing excludes the earlier batches.

## Time and resources

The rebuild ran from 00:18:00 through 05:45:46 Singapore time, about 5 h 28 min including waiting under local load. Multiple low-priority single-threaded processes ran concurrently. The maximum reported child resident set was 4,375,691,264 bytes, measured per process on macOS. This is distinct from the aggregate memory used by parallel processes. [Module data](modules.tsv) records the first successful build duration found in the listed batches for each module, with a source hash, build key and object digest. Times overlap. Digests of local binary artifacts can differ across environments.

## Results

* [Terminal check](Solution.log) and [restated theorem](statement.log) each report only propext, Classical.choice and Quot.sound.
* [Height](HeightAudit.log), [sharper estimate](SharpAudit.log), [budget at three](ThreeIndex.log), [intervals](CompleteIntervals.log) and [last reduction](Reduce64.log) are checked separately.
* The earlier [leanchecker replay](../logs/terminal-replay.log) covers the four terminal modules. The full build reported here uses Lean source compilation.

For a fresh serial run use the [repository instructions](../README.md#reproduce) in a new checkout. No previous receipts, certificates outside the repository or other proof repositories are needed.
