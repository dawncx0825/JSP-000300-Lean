# Erdős 364 · No three consecutive powerful numbers

Lean 4 formalization of the Erdős–Mollin–Walsh conjecture for consecutive integers, [JSP-000300](https://github.com/TheJustinSunPrize/awards/blob/f6ef7124a8569d2549c2614c6cf64e8da9b32d5e/problems/catalog-0201-0300.md#JSP-000300). The mathematical proof is due to [OpenAI, Theorem 1.1](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026). This repository contains the step-one formalization by @dawncx0825 using OpenAI Codex, including an alternative certified finite search. See [attribution](ATTRIBUTION.md) for the upstream source files and adaptations.

[Solution.lean](relative/Solution.lean) proves the following theorem in namespace `Erdos364`.

```lean
theorem erdos_364 :
    ¬ ∃ (n : ℕ), Powerful n ∧ Powerful (n + 1) ∧ Powerful (n + 2)
```

[Basic.lean](JSP300/Basic.lean) uses the definitions from the [pinned Formal Conjectures source](https://github.com/google-deepmind/formal-conjectures/blob/44b2fec0f6569f6c28d3f21218df1d903f960496/FormalConjecturesForMathlib/Data/Nat/Full.lean). Both 0 and 1 satisfy this predicate. The triple starting at 0 fails at 2. The [main statement](https://github.com/google-deepmind/formal-conjectures/blob/44b2fec0f6569f6c28d3f21218df1d903f960496/FormalConjectures/ErdosProblems/364.lean) is checked again in [Statement.lean](tests/Statement.lean) using a separate definition.

[Lean output](logs/statement-live.log) for the unconditional theorem and independent restatement

```text
'Erdos364.erdos_364' depends on axioms: [propext, Classical.choice, Quot.sound]
'StatementCheck.original' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The [isolated source rebuild](verification/README.md) passed for the [pinned proof commit](https://github.com/dawncx0825/JSP-000300-Lean/commit/d1344db5b7ea267daa381975388b9969ba17aa5e). All 1,553 modules have compiled receipts. The [second axiom check](verification/statement.log) agrees with the first.

## Reproduce

Use a fresh checkout on macOS or Linux, with elan, Bash, Python 3.9+, shasum and /usr/bin/time. The [toolchain](lean-toolchain) is Lean 4.34.1. The [manifest](lake-manifest.json) pins mathlib at d13f23b723b8a846827a245b89c10fc7d3f11612. The repository includes the required OpenAI source modules at d8a83e95f2784780115951f4e26343f0de305676 and their [license](vendor/LICENSE).

```bash
lake exe cache get
bash scripts/independent.sh
```

The second command checks the sources and certificate inputs, builds the entire import closure of Solution with Lean in a private directory, verifies build receipts, compiles the statement check and audits both declarations. The computation is substantial. Budget several hours. Rerun the command after interruption to resume. Use a fresh output directory for a cold proof build, e.g. `JSP300_OUTPUT=build/second bash scripts/independent.sh`. The upstream mathlib cache is the only prebuilt package dependency required beyond the toolchain and mathlib's own dependencies. [Verification status](STATUS.md) distinguishes the direct checks and the independent build.

## Proof map

1. [Basic](JSP300/Basic.lean) centers the triple, proves divisibility by four and decomposes the center as n = a²b³ with squarefree b.
2. [Height364](relative/Height364.lean) proves the spectral comparison and nb³ ≤ 2¹¹⁴. [SharpHeight](relative/SharpHeight.lean) and [ThreeIndex](relative/ThreeIndex.lean) strengthen the bound.
3. [Window12](relative/Window12.lean) excludes square centers and bounds b by b < 4096. [CompleteIntervals](relative/CompleteIntervals.lean) joins the remaining head and tail proofs except for one interval. [PartitionForms32](JSP300/PartitionForms32.lean) supplies that interval in [Solution](relative/Solution.lean). Every endpoint is checked in Lean.
4. [Table](JSP300/Table.lean) verifies all 46 recorded center exclusions. The full search rules out triples directly using additional constraints from the left neighbor. It does not assume completeness of the upstream search output.

[Mathematics](MATHEMATICS.md) · [Proof dependencies](PROOF_DAG.md) · [Sieve](SIEVE.md) · [Spectral analysis](SPECTRAL.md) · [Upstream](UPSTREAM.md) · [Certificates](CERTIFICATES.md) · [Axioms](AXIOMS.md) · [Earlier approaches](FAILED_ROUTES.md) · [Prior work](COMPETITION.md)
