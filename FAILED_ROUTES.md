# Limits observed

1. The two spacing results permit a finite exception and give no usable 2¹¹⁴ cutoff. The 4-full result in Beal assumes prime exponents unavailable for powerful inputs.
2. The Beal spectral theorem uses integer flags. The progression application needs coefficients in the quadratic base and a frame of relative conjugates. A substitution in the rational bridge cannot supply this. The independent target in Score isolates the large-center inequality actually used.
3. Checking rows or the GCC/Clang partition cannot prove enumeration. The diagnostic restricted to norms inferred from the table would miss a new pair with a new short norm.
4. A first jump verifier rejected (b,d)=(3,1). The last accelerated jump can reach a solution past the cap. The verified checker now tests that endpoint against the cap, and the proof uses the original cap in the endpoint case. An incomplete jump list still fails the regression test.
5. Checking all pairs by independent binary quadratic jumps would start from roughly 3.8 trillion raw (b,d) before filtering. The rectangular pilot covers 512 inputs and takes tens of CPU seconds. It is useful for proofs and debugging but extrapolation rules out this direct loop. The lattice reduction instead exposes a short vector with fifth-power norm bound. No large-scale enumeration was launched.
6. A nonsquarefree successor cube is possible in the original search. Restricting multiplicity checks to the canonical decomposition drops four visits at n = 15061377048200.
7. Using the generic frame estimate up to degree 11 would spend too much of the available logarithmic saving. The complementary roots give a sharper bound in degrees 9 through 12 and remove the need to classify the possible degrees in this step.

### Remainder before testing the square quotient

A candidate progression can include values for which the quotient after
floor division by b³ is a square although b³ does not divide the dividend.
This produced spurious survivors for b = 258 and b = 267. CubicTail.skip
now rejects the nonzero remainder separately. The progression proof was
recompiled, including the original case at 257 and both new intervals.

### Row alignment in compressed certificates

Counting packed digits alone is insufficient for choosing row boundaries.
The first test of a nonprincipal form with b = 15 and A = 3 cut a row before
the inner coordinate was exhausted. Lean rejected the affected words. The
emitter now starts a fresh batch only on a change of outer coordinate and
reconstructs every word independently from the claimed interval.
