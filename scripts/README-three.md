# The prime 3 and the small-kernel certificates

Run the commands from the project root, the directory containing `lean-toolchain`
and `scripts/`. Python generates witnesses using integer arithmetic. Lean
checks the witnesses and all coverage statements. The Python scripts are not
part of the logical dependencies of the Lean theorems.

## Files used in the proof

- `JSP300/ThreeJet.lean` and `ThreeSigned.lean` prove the local estimate at 3
  when 27 divides the product of the two neighbors. The relative modules
  `ThreePadic`, `ThreeFits`, `ThreeAdmits`, `ThreePrice` and `ThreeIndex`
  integrate the estimate into the global bound.
  `Erdos364.Relative.Three.budget` in `relative/ThreeIndex.lean` proves
  `Erdos364.Three.Budget`, defined in `JSP300/ThreeBudget.lean`.
- For `b = 2, 3`, the main modules `ThreeResidue`, `ThreeGate`, `ThreeGateR`,
  `ThreeTail`, `ThreeScan`, `ThreePrincipal` and `ThreeBridge` connect the
  height and congruence bounds with the principal-form enumeration.
  `ThreeHead2Part00` through `ThreeHead2Part07`, `ThreeHead3Part00` and
  `ThreeHead` prove the small-d part. These modules import
  `SieveApproxStreamTest` for its proven skip conditions.
  **Keep `ThreeHeadAudit`**. It defines `finish_two` and `finish_three`,
  used with the independent `Fraction2` and `Fraction3` tail certificates
  in `PartitionSmall` and `Partition3`.
- For `5 ≤ b < 64`, `ThreeHeadSmallBase`, `ThreeHeadSmallPart00` through
  `ThreeHeadSmallPart29`, and `ThreeHeadSmall` prove
  `Erdos364.Sieve.Approx.Band.ThreeHead.small` for every squarefree b in
  this range. The height here is `Sieve.Mid.limit b` and the inclusive
  cutoff is `Sieve.Approx.Band.threshold b`. Five rows at d = 1 use
  `Erdos364.candidate_exclusion` from `Table.lean` to exclude actual solutions of a Pell
  equation. The other rows use the verified compact stream.
- `ThreeTight` gives a smaller successor bound for `5 ≤ b < 16384`.
  `ThreeMask` justifies the residue tests modulo 9 and 7 on each cone.
  The `FormB*` tail proofs use these results through `Three.tight` and
  `FractionMask`. The cutoff stays the one computed from `Sieve.Mid.limit`.
- `relative/ThreeAudit.lean` and `JSP300/ThreeMaskAudit.lean` are optional
  checks. They print axiom dependencies or test sample masks. Neither
  supplies a proof used by the modules listed above.

## Regenerate the head certificates

These commands rewrite the generated Lean sources. Use a clean checkout to
compare their output against the committed certificates. They do not modify
the handwritten proof modules.

```bash
python3 -B scripts/three_heads.py
python3 -B scripts/three_heads_small.py
git diff --exit-code -- 'JSP300/ThreeHead*.lean'
```

| Range | Inclusive d cutoff | Progression rows |
| --- | --- | ---: |
| b = 2 | 2²² | 524,288 |
| b = 3 | 2¹⁹ | 43,691 |
| 5 ≤ b < 64, squarefree | threshold b | 2,655,404 |

The progression for b = 3 has step 12. Its block covers the cutoff
524,292 and `head3` restricts the result to 524,288. The last row in the
table counts five special rows and 2,655,399 compact-stream rows.

The tail emitters call `three_tail.py` for the two principal cases,
`three_tight.py` for the strengthened height, and `three_mask.py` for
the packed residue masks. The mask uses the bit at offset
`(j % m) * m + k % m` for m = 9, and adds 81 to the offset for m = 7.
Zero as a whole mask disables both filters. To inspect the principal
enumeration and an example of the two other helpers, run

```bash
python3 -B scripts/three_tail.py
(cd scripts && python3 -B -c 'from three_tight import limit; from three_mask import mask; print(limit(5), mask(5,2,1,0))')
```

## Source replay

Use the pinned Lean toolchain and the project's mathlib cache. The following
commands select a dedicated output directory and build one module at a time.
The main targets include the head proofs and the local and global estimates.
The separate cubic-tail certificates and the final problem theorem require
their own targets.

```bash
targets=(ThreeIndex JSP300.ThreeHeadAudit JSP300.ThreeHeadSmall JSP300.ThreeTight JSP300.ThreeMask)
python3 -B scripts/verify-source.py "${targets[@]}"
python3 -B scripts/source-build.py --output build/three "${targets[@]}"
python3 -B scripts/verify-source.py --compiled --output build/three "${targets[@]}"
```

For the optional audit modules, add `ThreeAudit JSP300.ThreeMaskAudit` to
the target list. The first verification command checks source references
and hashes. Only the final command checks the compiled receipts. Inspect
the per-module logs under `build/three/` for the output of `#print axioms`.
