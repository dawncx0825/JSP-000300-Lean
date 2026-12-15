# Verification status · 16 December 2026

**The unconditional theorem compiled.** See [Solution](relative/Solution.lean),
[raw output](logs/Solution.log), the [independent statement check](logs/statement-live.log)
and [axiom audit](AXIOMS.md). Both conclusions depend only on propext,
Classical.choice and Quot.sound. The direct build used a cache of the pinned
OpenAI dependencies. The four terminal modules passed [leanchecker replay](logs/terminal-replay.log). Project proofs and computational witnesses were
checked with Lean. The independent rebuild passed for the entire closure. See the
[verification record](verification/README.md) for the commit, timings, receipt
checks and final axiom output. No claim of third-party review is made.

The [source inventory](logs/official-source.log) covers 1,553 Lean modules,
including 736 upstream modules. Its 136,835,208 source bytes exclude mathlib.
The final declaration file is 329 bytes. The [two small ranges](logs/forms5-32.log)
and [last interval](logs/forms32-64.log) use 111 reduced forms. For the
upper intervals see the [head audit](logs/sieveHeadsAudit.log) and
[lift sweep](logs/lift-series.log). Timings are per process and overlap.
The source inventory itself does not establish successful compilation.
