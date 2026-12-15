# Step-one certificates

The four inputs named in [SHA256SUMS](certificates/SHA256SUMS) come from [OpenAI's verify directory](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/verification/computations/verify). The pairs.tsv columns are center, a, b, c, d, prime witness, multiplicity. Zero-based data row i generates excludeᵢ in Table and rowᵢ in Rows. The first checks only the prime and divisibility. The second checks both representations, squarefreeness, positivity, parity, height and membership in the twelve parameter families.

* generate.py reads primes.json values as a base and a list of prime factors with repetition. Lucas.certify proves primality from product equality and a full-order test in ZMod. Each distinct node is shared. Modular exponentiation recurses by squaring with an exact fallback. All numerical leaves use kernel reduction. No primality answer is imported from Python.
* cones.py proposes jumps. Cone.sound checks the entire cone geometrically and keeps the only possible endpoint. No step count, continued fraction approximation or search completeness assertion from Python is trusted.
* rows.py supplies the reverse implication. mem_iff_listed proves equality of the finite set and the pair search restricted to those kernels.
* scripts/search_source.sh downloads the upstream step-one program and verification material and checks agreement of the two archived compiler logs and paper constants. scripts/multiplicity.py instruments a copy of the C++ source under build. It narrows the search to the recorded b and possible short norms, and tracks the long vector through all swaps. This diagnostic uses a single CPU process. It does not rerun the global search.

The [traced vectors](certificates/visits.tsv) give 137 distinct visits, 71 combinations through the sign column, 64 through the short-side column, 47 through the two norms and 46 centers. Python checks both vector norms and real and imaginary parts with integers. The histogram at A = 1, 2, 3, 5, 27 is 116, 16, 2, 2, 1. The recorded inputs themselves only identify b and n. Matching multiplicities cannot prove completeness.

At n = 8, t is (±1,1) and s is (1,0) in the basis 1, √−2. Both choices of short side occur. At 465124, unit and conjugation choices in the Gaussian ring give four vector pairs and the two short sides give eight visits. At 15061377048200 the successor has both (D,E) = (3880899,1) and (143737,9), since 3880899 = 27 × 143737. The search allows a nonsquarefree E. The canonical table uses E = 1. The unique visit at b = 1022 has A = 27, X = 2, C = 38 and short s with normalized norm 57.

## The b = 1022 long lattice

The general determinant certificate checks the layer congruences of both proposed basis vectors and compares the absolute determinant with Aᵉ. In Order1022 the index is 19683 for (330,3),(401,−56). The short vector is (−69,−6) of normalized norm 57. The quadratic checker takes the exact stop 10249935337. With fuel 60 it proves that every possible long norm is 29527189. The equations are checked at (662353,11807). The [diagnostic script](scripts/nonprincipal.py) independently reports depths 40, 1, 56 and node counts 79, 1, 111. The script name refers to testing the method beyond principal lattice coordinates. The Lean proof requires no assumption about principality. No other short vector is covered by this particular example.

## Whole rows

The checker in Pair takes four vectors and a positive recursion budget. Two determinant checks ensure these vectors suffice. Each short side uses cut = ⌊bound^(1/5)⌋. The coordinates are bounded by the square roots obtained by dropping the other nonnegative terms of the Gram polynomial. The two long limits are ⌊(bound/d³)^(1/2)⌋ and ⌊(bound/c²)^(1/3)⌋. Nat.le_nthRoot_iff justifies all three floors. No floating arithmetic is used.

At (A,X,C) = (719,2,729) the discriminant parameter b is 524147. The implementation proves failure of every prospective pair at the full bound even without any final congruence or table filter. The [auxiliary calculation](scripts/full_form.py) counts four short t norms, 627,1329,844,1613, and one short s norm, 29. The 15 partner cones visit a total of 69 nodes with maximum depth 18, while the Lean certificate uses fuel 20. This excludes one row, not all forms with the same b. The count from [ranges.py](scripts/ranges.py) before squarefree and primitive filtering is 135003348 rows.

## Additional arithmetic sieve

[SIEVE.md](SIEVE.md) describes the independent arithmetic blocks for large b. The grid definitions and proofs of domain coverage are Lean declarations. Reduction checks the Boolean block results in the kernel. Python counts are diagnostics. The proof uses the analytic bound to place an arbitrary putative triple within the relevant bands. A successful grid check therefore does not supply the analytic bound. The remaining small-b form enumeration is a separate obligation.

## Successor split at b = 257

The head uses 32,768 potential d values in one residue class modulo 4 up through 131072. A gcd test, a square mask and coprimality reduce this to 9817 rows. All fractions are checked by kernel reduction. See [head data](logs/sieveHead257Data.log) and [head audit](logs/sieveHead257.log).

The direct tail uses 257 classes for cd modulo b with c ≤ 65153. Run `python3 scripts/lift-case.py 257 131072` to regenerate the inverse list. The [Lean verifier](JSP300/CubicBridge.lean) checks the end of the list, every required inverse, the strict cutoff for c and the end of each d progression. The [tail theorem](logs/CubicCase257.log) has also been rechecked after introducing the square residue filters. Its [join with the head](logs/Partition257.log) gives the full exclusion at this value of b.

## Packed congruence checks

For b ≥ 16 the successor is written c²d³. The strict tail begins after the
least positive multiple of 24 whose fifth power is at least the applicable
upper bound on the successor. The checker [LiftRows](JSP300/LiftRows.lean)
checks the tables of offsets modulo 18, including the exceptional range of c
when 3 divides n or 27 divides the successor. Supplying an invalid inverse
cannot remove a residue class. [LiftPack](JSP300/LiftPack.lean) reads a
36-bit digit per residue for larger batches. The first two batches use
ordinary lists of inverses.

A failed divisibility test and a nonsquare quotient are separate reasons
to rule out a candidate. In particular the floor quotient can be a square
even when division has a nonzero remainder. See [CubicTail](JSP300/CubicTail.lean).

## Principal cubic sectors

The producer [fraction.py](scripts/fraction.py) uses integer arithmetic to
find rational approximations. The checker [FractionTree](JSP300/FractionTree.lean)
consumes a low bit first. A zero splits a cone along its diagonal and checks
the boundary explicitly. A one reads the direction and a coprime numerator
and denominator, each in base 2³². The determinant inequality in
[SieveCubicApprox](JSP300/SieveCubicApprox.lean) certifies the whole cone.
The verifier fails on fuel exhaustion. The two signs of the real coordinate
are checked consecutively, using the same remaining stream. Rows start
with independent words and end at zero. Generating a word does not establish
its correctness.

## General reduced forms

The producer in [form_rows.py](scripts/form_rows.py) selects the two bases
using exact integer arithmetic. Lean checks the determinant and ideal
membership at each power. For each of three short cones, the mask verifier
enumerates residues of the two short coordinates modulo 9 and modulo 7.
A missing bit must make the cubic fail on every residue pair of the long
coordinates. Only the soundness direction is needed. The producer can
leave extra ones in the mask.

If the reduced cross term is zero or twice its parameter equals the
leading coefficient, conjugation preserves the ideal. [FractionMirror](JSP300/FractionMirror.lean)
orients the short vector so its real and imaginary parts have nonnegative
product. [FractionReflect](JSP300/FractionReflect.lean) eliminates an entire
cone in this case, checking the exceptional axis separately.

In each nonempty cell, the low 40 bits encode M. The verifier proves d ≤ M
from c²d³ ≤ H and the independently checked inequality H < c²(M+1)³.
The remainder of the word certifies the long-vector sectors. Cell words
are concatenated in increasing order of the outer and then inner coordinate.
A batch boundary must coincide with a complete outer row. A separate
regrouping assertion in the producer checks this property.

### Square filters in the lifted progression

[LiftSift](JSP300/LiftSift.lean) checks that all squares modulo 64, 63, 65,
187 and 437 occur in the supplied bitsets. A surviving quotient must
also equal the square of its integer square root. The exceptional branch
of the progression uses the proven smaller height both at the c cutoff
and at the termination test for d. The [regression checks](tests/Regression.lean)
include the two floor-square examples, one genuine solution of the
adjacent-pair equation, an exhausted search and a damaged residue mask.
