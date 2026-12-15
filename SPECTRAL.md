# From the Beal spectral inequality to the quadratic comparison

This report tracks the separate relative spectral proof in [relative](relative). The quadratic spectral inequality remains open in Lean. The target is `Erdos364.Score.Comparison` in [Frame.lean](JSP300/Frame.lean).

All upstream paths below refer to OpenAI's [Beal Lean sources](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal) and [EMW manuscript](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex) at d8a83e95f2784780115951f4e26343f0de305676. Line numbers of the manuscript refer to the local copy in `reference/emw.tex`.

## Scope of the checks

A separate Lean process imported the cached `OAI.NumberTheory.Beal.SpectralBound.Inequality` together with this project's `StabilityGain`, `StabilityInactive` and `StabilityLines`. The type of `Spectral.inequality` is `Spectral.SpectralInequality`. Its axiom list was exactly `propext`, `Classical.choice` and `Quot.sound`. The same probe proved the theta identity below with the same axiom list. See local diagnostics `logs/StabilitySpectralProbe.{lean,log}`. This checks an existing build from the JSP780 cache. The default build of JSP300 is independent of that cache of Beal modules.

I followed the OAI imports from `SpectralBound/Inequality.lean` in this source tree. The closure includes 774 OAI files and 150,400 lines. Of these, 81 files with 11,091 lines depend transitively on the specific module `OAI.NumberTheory.Beal.Spectral`, counting the module itself. They split into 31 Calibration, 19 JetBounds, 15 SpectralBound, 14 NeutralSubstitution and 2 Spectral files. Seven import the module directly.

- `Spectral/Basic`, `JetBounds/JetLaws`, `SpectralBound/Inequality`
- `Calibration/TaperAuxPlace`, `Calibration/Move`
- `NeutralSubstitution/LocalBoxes`, `NeutralSubstitution/Syntax`

These counts describe dependencies. Other modules, especially `Jets`, contain absolute arithmetic that the new proof must handle explicitly. The analytic inputs `Cone.costs`, `bose`, `univBose`, `profiles`, `Degree.penaltyTheory`, `Gauss.existence`, `WindowPrice.sensorFormula`, `WindowPrice.from_inputs` and `PrimeEstimate.result` are promising unchanged imports. Keep their field parameter equal to E.

## Exact changes of variables

Take F = ℚ(√3), f = 2, E/ℚ Galois and totally imaginary, k = [E:F], e = 2k. Write H for the subgroup of Gal(E/ℚ) fixing F. Retain all e embeddings in the arithmetic of E, including averages at infinity, and use H for the k rows of the graph. The required data are specified in EMW 1250–1353, the inequality in 1396–1411, and the passage to a projective bound in 13290–13372.

| Object | Beal source | Required specialization |
|---|---|---|
| Flag | `Spectral.lean` 23–55, determinant-one integer matrix | Use determinant-one matrices over 𝓞 F, sufficient for the twelve explicit bases. Map the entries into 𝓞 E. Demand jet control relative to F. |
| Stability | `Spectral.lean` 72–75, every E-line, ρ > R | EMW requires ρ > R/2 on F-lines. For our data the stronger inequality is available since `Stability.stability` gives ρ > 9.69, and `Stability.any_line` works over an extension. |
| Slots | `Spectral.lean` 88–100, τ ranges over Gal(E/ℚ), with padding and two zero rows | Assign a row to each τ in H, with multiplicity. Prove rank two from at least two distinct directions. |
| Metric | `Spectral.lean` 64–66 and 106–119, Ξ = I + T* T | Use Ξ = I + exp(−4B/e) T* T. In the fee, apply the archimedean embedding to the flag row too. |
| Local term | `Spectral.lean` 121–124, Ψ + 2Rδ − wS | Ψ + 2Rδ − 2wS. The prime score uses Ψ − w log 2 after estimating the fee. |
| Right side | R(j + 2B + 4θ) | R(j + B + 4B/e + log 12 + 4Θ), since 2D_F = log 12. |

`Band.lean` admits endpoints √3/8 and √3, giving R = 7/√3 and B = log 8. On that band the checked identity is

    Spectral.theta band + (1 − γ)/14 = Score.theta.

The old theta is smaller since γ < 2/3. Thus any proof retaining the old sensor constant with the required multiplier 4 can be weakened to the desired one. The marker counts still require proof. For Ψ, the substitution u = exp t identifies the measure in `Spectral.Flag.psi` with du/u on the band. The integrands agree by subtracting w from all three entries of min(2w, 2c/u, w+d/u), costing exactly B w. [RelativePsi](relative/RelativePsi.lean) proves this change of measure using the density of logHaar. It also proves the theta identity and strict inequality, the band length and width, and the two local score formulas. `Stability.local_score` evaluates the latter integral after both the B w subtraction and the subsequent w log 2 fee. `Stability.inactive_score` handles zero weight.

The absolute values must also be matched. By `FinPlace.abv_pow_deg` in `../Transcendence/Arith/Place/Defs.lean`, the mathlib absolute value is the upstream absolute value raised to the local degree. Thus `Stability.mass` and `Stability.ell` as defined in this project already include the place weight after division by e. Apply this conversion once. In particular, apply `Flag.psi` to unweighted inputs before multiplying by the place weight, or prove its homogeneity and pass weighted inputs.

## Why a single rational change of coordinates fails

This argument is mathematical and separate from the compiled interface probe. The twelve target directions are an invertible projective image of the twelfth roots t. If a projectivity g sends at least three such t to rational directions, uniqueness from three pairs gives a representative over ℚ(ζ₁₂). Let σ send ζ₁₂ to ζ₁₂⁵. For every rationalized direction, g^σ(t⁵) = g(t). Writing (g^σ)⁻¹g as (a t + b)/(c t + d), all such t are roots of the nonzero polynomial c t⁶ + d t⁵ − a t − b. There can be at most six.

This rules out a single chart simultaneously rationalizing all twelve. Applying the same height estimate twice would contribute a leading coefficient 2R/6 > 1.34 on log n. At exponent two the gain per log n is only 2 − 2/√3 < 0.85. Simply summing two such bounds would lose the required slope. The obstruction leaves open other reformulations.

## Keeping the absolute prism

The separate experiment under [relative](relative) retains the absolute Fontaine construction. Its results are independent of the default Lake build. Fix a rational prime p, a shift m, and one embedding φ of F into ℂ_p. Let Λ be the k embeddings of E restricting to φ.

1. [RelativePrism](relative/RelativePrism.lean) proves `joint_prisms`. Use the same `Fontaine p` for E and F. In `Jets/PrismTensor.lean` 80–118, `R K` is A ⊗_ℤ 𝓞 K. Build the map R F → R E with `pair`, `incl` and `const`. Check compatibility with `ev` by `pair_ext`. Let a,b be the images of the two F factors `eta` for φ and its conjugate. Then ξ = a b. At σ in Λ, a evaluates to zero and b to a constant c independent of σ.
2. [RelativeDisc](relative/RelativeDisc.lean) and [RelativeContact](relative/RelativeContact.lean) prove `quadratic_discr` and `contact`. The latter gives ‖c‖ = ‖2φ(√3)‖. For the lower bound use `Fontaine.test` and `test_dvd` on √3 at the conjugate branch. For the upper bound order the two F branches with φ last in `Fontaine.contact_discr` and use |disc F| = 12. See `Jets/PrismSeparation.lean` and `Jets/PrismConstruction.lean` 20–57, 99–128. The index of 1,√3 in 𝓞 F has square dividing 12. The real quadratic Minkowski bound excludes index 2.
3. [RelativeFiber](relative/RelativeFiber.lean) proves `fiber_card` and `Along.associated_factor`. For each σ in Λ, η_σ divides a by the evaluation kernel. Multiply these divisibilities by induction, since the other factors evaluate to nonzero elements at σ. Do the same for b and the complementary fiber. Their product is ξ, regular by `xi_regular`, so a and b are associated to the corresponding products of E factors. This step does not require a domain assumption on R E.
4. [RelativeJet](JSP300/RelativeJet.lean) and [RelativeClear](relative/RelativeClear.lean) prove `Jet.relative_good_root` and `Along.relative_jet`. Rescale the absolute jet by D' = c D. Since ‖c‖ ≤ 1 the two error inequalities persist. The product rule at r² = 3 bounds ‖2r D r‖ by one, hence r is good for D'. When clearing the slope x in `JetBounds/Clear.lean` 100–174 take y small enough to clear the original D x as well. On σ in Λ replace ξ [y D x] by a [y D' x] modulo η_σ². Indeed a is divisible by η_σ and b [y D x] − [y D' x] has zero evaluation. This uses only evaluation of the chosen lifts. Keep the absolute pivot correction, which already works at every branch.
5. [RelativeBlock](relative/RelativeBlock.lean) proves `over_quadratic`. Reuse `JetBounds/FullRank.lean` 211–246 and `JetBounds/Coefficients.lean` 249–323. For j = 1,2 define the relative block by applying `star (b^j)` to `T.block I m j g`. By `Coeff.Full.ker_factor` this equals `ker (a^j) (T.F I g)` when 2j ≤ budget.n. Multiplication by a sends the second block to the first and kills the first, as required in `JetBounds/Savings.lean` 79–91 and 155–181. The capacity of the combined two layers is k times the sum of their areas by `loss_prod_eq_of_dvd`, `loss_eta` and the factorization in step 3. The original ξ-based fullness proof, `Frame.jet` and unramified sweep remain absolute.
6. [RelativeConjugate](relative/RelativeConjugate.lean) and [RelativeDoubled](relative/RelativeDoubled.lean) prove the relative contact bound `fiber_log`. Order the entire Λ before its complement in `contact_discr` for E. The cross terms contribute k log ‖2φ(√3)‖ by steps 2–3. The two within-fiber sums agree after transporting the order by an automorphism of E exchanging fibers. Use its induced ring automorphism of R E and the equality of evaluation kernels to compare the norms of the transported η generators in both directions. This gives the discount for one fiber with the contribution of F removed. Check the normalization against EMW 7640–7768 and 12929–12950.

7. [RelativeRows](relative/RelativeRows.lean) and [RelativeClearing](relative/RelativeClearing.lean) prove that the restricted Galois group indexes Λ and that the conjugate coefficients satisfy the required second order congruence at every embedding in Λ. [RelativeActual](relative/RelativeActual.lean) obtains such compatible prisms for the projective field associated with each integer n > 1.
8. [RelativeEnvelope](relative/RelativeEnvelope.lean), [RelativeSavings](relative/RelativeSavings.lean) and [RelativePrice](relative/RelativePrice.lean) prove the local capacity estimate on each tile D. Write A for the height of the weighted flag, U for the truncation, and δ for the negative logarithm of the pivot norm. The defect is bounded by

       k (2 (U − A) len D − Ψ D − 2 δ width D)
         + (log ‖disc E‖ₚ − k log ‖12‖ₚ) width D.

   The code reuses the absolute two-layer optimization for the real parameters only. The actual linear forms use entries of the quadratic base. The theorem `sum_remainder` sums these bounds over the partition without changing the discriminant correction.

The early development probes used a cache of pinned upstream modules. The final source build uses the vendored closure. See [the proof build](scripts/independent.sh).

## Local realizations

[RelativeJetLaws](relative/RelativeJetLaws.lean) separates the relative leaf and overlap requirements from the absolute `JetAPI`. The proof [RelativeLocalJets](relative/RelativeLocalJets.lean) supplies both APIs in `Erdos364.Relative.local_jets`. As for the absolute result, this theorem takes a `Profiles` instance. It requires finite Galois E/F and Galois E/ℚ. [RelativeAvailable](relative/RelativeAvailable.lean) realizes the selected prism. [RelativeMark](relative/RelativeMark.lean) ranks the markers by H, and [RelativeLeaf](relative/RelativeLeaf.lean) proves their profile supply. The relative marker count is k even when slots repeat.

[RelativeInputPrice](relative/RelativeInputPrice.lean) uses σ fixing the base coefficients to expand each conjugate row in the same flag. [RelativeMeet](relative/RelativeMeet.lean) bounds the cost of the meet of the two-layer marker and the flagged taps after paying the tile defects. The gain is at least

    k (2 B A + Ψ + 2 R δ) − R (log |disc E|ᵥ − k log |12|ᵥ) − 4 loss.

[RelativeDescent](relative/RelativeDescent.lean) descends the bounded precision, and [RelativeExtraction](relative/RelativeExtraction.lean) proves the two supply laws. This follows the first-stage modules and [QuadraticInput](relative/QuadraticInput.lean). The 11 declarations in [RelativeJetsAudit](relative/RelativeJetsAudit.lean) have only the three standard axioms listed above.

## Neutral substitution over a quadratic base

[NeutralRule](relative/NeutralRule.lean) states the discount R/2. [NeutralFrob](relative/NeutralFrob.lean) proves by quadratic reciprocity and Euler’s criterion that a prime p ≡ ±1 (mod 12) acts trivially on √3, whereas p ≡ ±5 sends it to −√3. The `Input.exists_slot` theorem gives τ = σ⁻¹ frob v in H whenever the prescribed action matches σ. [NeutralDenominators](relative/NeutralDenominators.lean) uses the filtered θ theorem of `PrimeResult` to compute the limiting log denominator size.

[NeutralBoxes](relative/NeutralBoxes.lean) rotates the flags by the absolute automorphism σ. At a denominator place it uses the row frob v(x) and permits a double denominator, with the remaining coefficients integral. [NeutralCoercive](relative/NeutralCoercive.lean) applies stability to the inverse rotation of a row. This yields arbitrarily high bands with bounded gaps on which a full basis has the required size and local constraints.

A key difference from the absolute argument is that the good bands need not coincide across σ. [NeutralPeriods](relative/NeutralPeriods.lean) chooses a common large prime by applying the approximate Chinese remainder argument to the finite product of all offset sets. If each candidate prime failed, each candidate would specify its own bad σ and phase. One simultaneous phase approximation then contradicts the tuple of good offsets. [NeutralAux](relative/NeutralAux.lean) assembles the bases.

The period uses e log p, so a shift by a full period acts by frob v to the e-th power, which is the identity. [NeutralCover](relative/NeutralCover.lean) and [NeutralTile](relative/NeutralTile.lean) prove saturation and the tap increment estimate with a different band family per σ. This works for any sufficiently large unramified auxiliary prime. The construction uses the absolute prime estimate for that choice.

[NeutralRows](relative/NeutralRows.lean) reads a flagged basis or a row with the double denominator. [NeutralStar](relative/NeutralStar.lean), [NeutralBalance](relative/NeutralBalance.lean) and [NeutralTransmission](relative/NeutralTransmission.lean) bound the costs of the auxiliary tests. [NeutralGap](relative/NeutralGap.lean) supplies the gap estimate, giving [NeutralSubstitution](relative/NeutralSubstitution.lean) by the product formula. The conclusion `Erdos364.Relative.Neutral.rule` takes the OAI prime estimate and two filtered prime estimates as theorem parameters. It can be checked with `bash relative/check-neutral.sh` after the local realizations. All 13 declarations in [NeutralAudit](relative/NeutralAudit.lean) use only the standard three axioms.

## Global interfaces

The first design above uses the shifted graph metric from EMW. The current target [FlatInput](relative/FlatInput.lean) takes uniform packet widths instead. Its metric is Ξ = I + T* T, and its right hand side is R(j + B + log 12 + 4Θ). Thus the graph scaling and the matching additive correction 4B/e are both absent. The analytic inputs and comparison are being assembled in [UniformSpectral](relative/UniformSpectral.lean).

The two disjoint analytic requirements are the unfiltered estimates from `PrimeEstimate.result` and the two residue class estimates in [RelativePrime](relative/RelativePrime.lean). The filtered θ estimates supply the denominator densities. The filtered Mertens estimates give the rebates in [SpecRebate](relative/SpecRebate.lean). The count by relative restriction avoids prescribing a full automorphism of E. The unfiltered estimates support the auxiliary prime choice and the cooling cost.

The proof must further supply the field, all flag and stability hypotheses, and an archimedean comparison for the unscaled graph. The limiting bound for j − 2Σ n_v δ_v is then 2 h_sp + log(k/2). The fee bound 2S ≤ log 2 + 2ε gives error 2ε Σ n_v w_v. The target takes ε = 0 at k = 12 and ε = 2 exp(−2h) otherwise. The total weight bound and 2 ≤ k ≤ 12 with k dividing 24 yield `Score.Comparison`. The existing `Score.height_of_comparison` handles the numeric conclusion.

The staged local checks are separate from a clean build with pinned sources. A successful comparison must use closed proofs of the two filtered prime estimates and the entire spectral bound. The final axiom audit must include the comparison and the requested theorem.
