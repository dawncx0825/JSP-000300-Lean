# Dependencies

[Erdos364.erdos_364](relative/Solution.lean) is unconditional. The final chain uses
[Reduce64](relative/Reduce64.lean) with [PartitionForms32](JSP300/PartitionForms32.lean)
and [ThreeIndex](relative/ThreeIndex.lean). The tables below record the sequence of
earlier reductions. A condition in an earlier interface may be discharged later
or superseded by a different route. See [the terminal check](logs/statement-live.log).

## Earlier interfaces

| File | Result | State |
|---|---|---|
| Basic | Exact definitions, endpoints, congruence, centered equivalence, valuation, existence, uniqueness | Proved |
| Lucas → Table | Recursive kernel proof of 75 primality nodes and exclusion of all 46 centers | Proved |
| Reduction | Integer caps and noTriple_of_bounds | Proved implication |
| Height | ProgressionEstimate implies HeightBound | Proved implication |
| Score | Local lower bounds, active sum comparison, FrameEstimate implies HeightBound | Proved implication |
| Cone → Branches → Rows | Geometric checker, twelve full fixed-kernel branches, exact table correspondence on them | Proved |
| Rectangle → Boxes | All b from 1 to 32 and odd d from 1 to 31, at full search height | Proved |
| Gauss → Norm → Mixed → Vectors | Unimodular reduction, integral t,s, layer divisibility, index bound and block partition | Proved |
| Primitive | Coprimality of the reduced coefficients via a Bézout identity | Proved |
| Remaining | Assemble the two unresolved inputs into the exact target | Proved implication |
| Score.FrameEstimate | §15.5 large-center spectral upper estimate | Open at this checkpoint |
| Remaining | Exclude new centers for the remaining kernel pairs | Open at this checkpoint |

No branch infers coverage from previous search logs. Imported conditional statements are explicit parameters. For exact types inspect the files and tests/Audit.lean.

## Further verified reductions

| File | Result | State |
|---|---|---|
| Interval → Frame | Euler's constant, interval loss, split height rounding and degree error | Proved |
| Assemble | noTriple_of_comparison_and_search | Proved implication |
| Ideals → Multilinear | Power membership, mixed divisibility and primitive vectors | Proved |
| LongForm → LongSearch | Quadratic and cubic sign pruning, mediant recursion and completeness | Proved |
| Examples | Two fixed-vector open sectors over the full permitted height | Proved |
| Basis → Index | Determinant test and layer verifier for an ideal power | Proved |
| Forms → Gram | Exact integral coefficients for both degrees, normalized Gram polynomial | Proved |
| Sectors → Cover | Three sectors up to sign, coordinate coprimality and endpoint handling | Proved |
| Score.Comparison | Specialized upper estimate before degree and split-height rounding | Open at this checkpoint |
| Short-vector and outer enumeration | Exhaust every reduced form and both choices of short vector | Open at this checkpoint |
| Order1022 | Full search of J³ for b=1022, A=27 and fixed s=(−69,−6) | Proved |
| Directions → SimpleRoot | All twelve unimodular target flags, simple residual root away from 2 and 3, wedge slope | Proved |
| Short → Pair | Bounded primitive coordinate enumeration and both choices of short side | Proved |
| FullForm | Full-height exclusion of the single reduced form (719,2,729) | Proved |
| Symmetry → Census | Conjugating vectors and changing generator signs gives X≥0, ε=1 | Proved |
| Census | Every remaining reduced form passes the row goal | Open at this checkpoint |
| Proximity → Rescale → Active → JetRoot → JetActive → JetFlag → ActiveEstimate | Local estimates at every active prime | Proved |
| Eta → JetWild → JetFraction → Inactive | Inactive ratios and the half loss at 3 | Proved |
| Stability* → PrimeMass → PrimeSupport → PrimeScore → Prepared | Ambient stability, total weight and earnings | Proved |
| SplitHeight | Finite and archimedean product formula for the scaled pair | Proved |
| CoverFieldComplex → Orbit → Conjugates → CoverFieldPoint* | Galois point field, totally real quadratic base, relative degree 2 to 12 | Proved |
| ArchRoot* → Complement → FrameError | Projectors, complementary roots and IndexEstimate implies Comparison | Proved |
| RelativeJet | Rescale an absolute jet to control the quadratic generator | Proved |
| Relative spectral inequality → IndexEstimate | Descent, metric, relative calibration and global comparison | Open at this checkpoint |
| Sieve* → Sieve15 | Conditional reduction to FineCensus (2^15) | Proved |
| FineCensus (2^15) | Uniform proof for all remaining rows | Open at this checkpoint |
| Approximation | Weak approximation and simultaneous integer denominators | Proved |
| PointNorm → PointHeight | Finite norms of the quadratic form, balance and exact product formula | Proved |
| CoverFieldPointEmbeddings → CoverFieldPointProjection | Injective relative conjugates with the inverse-conjugation permutation and sharp energy bound | Proved |
| SieveBatch → SieveBatchRun | Alternative right-neighbor check over 32736 ≤ b < 32768 | Proved |
| CoverFieldLabels → CoverFieldPlaces → CoverFieldDescent → CoverFieldWeights | Projection of finite-place labels, local degrees, transfer of the weight and stability bounds | Proved |
| PointRows → FlagLength | Split log length at every relative embedding and mean flag log length | Proved |
| GraphGram → GraphBound → GraphPositive | Normalized projectors, graph energy and positivity | Proved |
| GraphDual → GraphScale → GraphCost | Inverse estimate and trace bounds for the rescaled graph | Proved |
| RowLimit | RowInequality and MetricEstimate imply the scalar comparison for the given point | Proved |
| PointMetric → PointIndex | Construct the actual metrics at all embeddings and discharge MetricEstimate | Proved |
| GraphChange → GraphInvariant | Change of coordinates preserves volume and flag costs | Proved |
| PointBound | RelativeBound implies IndexEstimate and gives the conditional conclusion using FineCensus 32736 | Proved |
| CoverField.RelativeBound | Relative spectral estimate for integral representatives of the point | Open at this checkpoint |
| SievePQA → SieveSquare → SieveSquareTest | Certified search with square center and both neighbor kernels at most 64 | Proved |
| SieveSquareBridge | Reduce square centers to Head and Tail, given the frame estimate | Proved |

## Relative branch with cached OAI dependencies

- QuadraticInput fixes the relative field, rows, band and local jet hypotheses. The local place transfer in CoverEmbedding, CoverScale, CoverPadic, CoverRows, CoverFlags and CoverFits provides its fit condition. See [eleven checks](logs/CoverAudit.log).
- QuadraticStable uses nonnegative weights and the twelve projective directions to bound every line over the point field. QuadraticRows identifies the Gram sum. QuadraticActual packs those rows with the local hypotheses. QuadraticConjugate, PointRaw, PlaceAverage and QuadraticMetric recover the two infinite-place averages.
- QuadraticSum and QuadraticTransfer evaluate the finite-place sum with the degree factor exactly once. QuadraticBridge then proves [Relative.conditional](logs/QuadraticAudit.log) with exactly the spectral and finite hypotheses.
- RelativeLocalJets supplies the relative two-layer capacities for the proof of the spectral inequality. [Eleven checks](logs/RelativeJetsAudit.log) cover the new local rules. Neutral substitution, calibration, and global comparisons are developed separately. A version using uniform packet widths has a distinct statement in FlatInput.

## Closed analytic path

| Modules | Result | Check |
|---|---|---|
| PrimeCharacter through PrimeMertens | Both weighted prime estimates, including flexible endpoints | [PrimeAudit](logs/PrimeAudit.log) |
| RelativeLocalJets, NeutralSubstitution | Relative jets and neutral substitution with half-density discount | [Jet audit](logs/RelativeJetsAudit.log) and [neutral audit](logs/NeutralAudit.log) |
| CalFinal, SpecWarm, SpecGlobal | Calibration, realization, limiting global inequality | [Combined proof](relative/UniformSpectral.lean) |
| UniformPoint, UniformRow, UniformBridge | Unscaled graph and transfer to the point field | [Specialization](relative/UniformBridge.lean) |
| Height364 | Unconditional comparison, frame and height, conditional nonexistence | [HeightAudit](logs/HeightAudit.log) |
| Sieve.FineCensus 32736 | Full finite search below the proved threshold | Open at this checkpoint |

The earlier shifted graph interface remains an alternate sufficient condition. The closed height path uses the uniform version.

## Current finite obligations

The alternate cubic-lift path can bypass the lattice census. [Height14](logs/Height14.log) combines the sharper budget with the ten verified grids in [Sieve14](logs/Sieve14Audit.log). For every hypothetical triple, n b³ < 2¹⁰⁹ and b < 16384. [Finite364](logs/Finite364.log) excludes b = 1 via [the complete square partition](logs/sieveSquareChunk20.log). [Partition257](logs/Partition257.log) excludes b = 257 via the matching head and tail at 131072. Consequently the exact remaining inputs to Relative.remaining_split are Finite.Block 2 257 and Finite.Block 258 16384. Each interval is half-open. Each Exclude requires a center representation, a triple and the proved bound on the successor.

## Reduction with the 3-adic estimate

* ThreePadic, ThreeFits, ThreeAdmits, ThreePrice and ThreeIndex give
  Relative.Three.budget. The numerical hypotheses are stated in ThreeBudget.
* LiftJump and LiftFast refine the congruence sieve. LiftRows handles
  disjoint residue intervals. Partition258 and Partition270 combine
  the tail with SieveHeads258 and SieveHeads270. Window300 instantiates
  both uses of Three.Budget and adjoins case257.
* Sieve13 assembles 16 checked grid modules. Its bound and the square
  case are combined with Window300 in Relative.remaining13. The two
  block hypotheses are still open.
* SieveCubicApprox → FractionSector → FractionTree gives the common
  determinant test. FractionPrincipal supplies a StepSound proof to
  ThreeScan. FractionCover and FractionScan use three cones in each
  ideal lattice and work with general primitive binary quadratic forms.

## Principal and general cubic tails

ThreePrincipal and ThreeBridge reduce b = 2 and 3 to the principal
lattice. ThreeHeadAudit checks the heads. Fraction3 and Partition3
resolve the second tail and combine both halves for b = 3. In
Window3 the budget input is discharged by ThreeIndex.

For the general form, FractionMirror uses conjugation to select a sign
when the ideal is invariant. FractionScan supports a position-dependent
filter with a proof of its safety. ThreeMask and FractionMask supply that
proof using the normalized cubic. FractionReflect removes a cone when the
sign condition rules it out. FractionRange checks the small c cutoff,
the exception at 3 and the passage to a full tail theorem. ThreeTight
supplies the upper bound on the successor. FormB15 and FormB21 are the
first two completed instances. They apply to the strict tail only.

## Joining the first intervals

* Fraction2, ThreeHeadAudit and Partition3 imply PartitionSmall.block2
  (declaration `Erdos364.Finite.block2`). The case 4 is impossible by squarefreeness.
* Window5 uses the unconditional budget from ThreeIndex to discharge that input.
* SieveHeads300 covers the inclusive range d ≤ threshold b. LiftRun300
  covers the strict complement. Partition300 combines the proofs, and
  Window400 supplies the budget and joins the result with Window300.
* [remaining400](logs/Window400.log) still takes Block 5 257 and Block 400 8192.

## Refinement at 4096

Sieve12 proves the strict cutoff from the budget at 3 and a frame estimate.
[Window12](relative/Window12.lean) supplies these two inputs and reuses
the square-center exclusion, the initial [2, 5) interval, and [257, 400).
[PartitionEarly](JSP300/PartitionEarly.lean) combines ThreeHeadSmall with
FormB5, FormB6 and FormB7. Square factors exclude 8 and 9.
[Window10](relative/Window10.lean) supplies the remaining budget and
discharges [5, 10). The two remaining intervals are explicit hypotheses.

## Last interval

[CompleteIntervals](relative/CompleteIntervals.lean) combines the blocks
[5,32), [64,128), [128,257), the 36 intervals of width 100 beginning at
400 through 3900, and [4000,4096). The missing [32,64) range is an
explicit parameter. [Reduce64](relative/Reduce64.lean) supplies the budget
and applies Window12. Each pair of adjacent endpoints is checked by Lean.


## Closure

[PartitionForms32](logs/PartitionForms32.log) supplies Block 32 64 with
the budget parameter. Relative.Three.budget discharges that parameter.
The application in Solution has no arguments or local assumptions left.
