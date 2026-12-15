# Reducing the outer search

These reductions target the original triple. They can use either neighbor to exclude a case. They do not claim to settle the stronger task of enumerating all consecutive powerful pairs. All arithmetic checks here use Lean kernel reduction. The Python counts are diagnostics, independent of the logical argument.

## Perfect cubes

Suppose the center is b³ with b squarefree. Since 4 divides the center, b is 2 modulo 4. If 3 does not divide b+1, then b+1 is powerful. Indeed b³+1 factors as (b+1)(b²−b+1), and a common prime divisor of these factors must divide 3. Otherwise 3 does not divide b−1, and the same argument on b³−1 shows that b−1 is powerful. Write the chosen neighbor of b as u²v³. For b ≤ 2¹⁹ we have v ≤ 80 and u ≤ ⌊√((2¹⁹+1)/v³)⌋. Testing the congruences leaves 34 and 252 decompositions on the two branches. SieveCube proves that a prime in a list of 22 primes occurs to exponent one in at least one of b³±1 in every such case. See scripts/sieve_cube.py and logs/sieve_cube_witnesses.log. The proof needs no assumption on the completeness of the proposed prime list.

Consequently a triple with center n = a²b³ and nb³ ≤ 2¹¹⁴ has a ≥ 2 and b ≤ 416127.

## Local gains and congruences

SieveScore works from Score.FrameEstimate, an outstanding analytic input. At primes above 3 with exponent m ≥ 3 the estimate √(m²−1) ≥ 0.942805m gives gain ≥ 1.0226m. At 3 the corresponding argument uses √(u²−1) ≥ 0.968u for u ≥ 4. At 2 we charge 0.54 for m=2, 0.76 for m=3 and 0.16 otherwise. At 3 the charge is 2.021 for m=0 and 0.91 otherwise. For log n ≥ 27.4 summation gives

    0.34258 log a + 1.04577 log b ≤ 10.607 + fee2 log 2 + fee3 log 3.

If 3 does not divide n then the powerful neighbor divisible by 3 is divisible by 9. Reducing a²b³ modulo 9 gives a ≡ ±1. Thus a ≥ 8. If the exponent of 2 in n is 2 then a ≡ 2 mod 4. If that exponent is 3 then a is odd. SieveRange proves b < 147456, and b ≥ 82944 forces 3 ∤ n. If b ≥ 131072 then a is 10, 17 or 19.

## Removing small factors

SieveRough works with an integer P satisfying a finite cover test. For all j from 2 through k, gcd(j,P) must exceed one. Define r = m/gcd(m,P³). If r is coprime to P, then it is coprime to the divisor removed from m. Hence powerful m would imply powerful r. For 0 < r ≤ k⁵, writing r = u²v³ forces at least one of u,v to be 1, since otherwise both exceed k by the cover test. To disprove powerful m one can now test that r is neither a square nor a cube. Modular masks give fast necessary conditions for each power, with exact Nat.nthRoot as a fallback. Every mask is checked on every residue.

SieveEdge checks both neighbors of the center in the interval 131072 ≤ b < 147456. The cover uses k = 4600. After the elementary parity and divisibility gates the three values of a leave 8192, 2731 and 2731 inputs respectively. See scripts/sieve_range.py. SieveCap.conditional17 reduces the conjecture to Score.Comparison and FilteredCensus (2^17).

## The interval from 2¹⁶ to 2¹⁷

SieveBands proves the following six half-open ranges. The entries are strict upper bounds for a according to the exponent of 2 in n, assuming 3 ∤ n. In the remaining case 3 ∣ n we have a < 6 and b < 82944. The logarithm comparisons use the exact factorizations of the range endpoints into powers of 2 and 3 and rigorous upper and lower bounds for both logarithms.

| b from | b below | exponent 2 | exponent 3 | higher | pairs |
|---:|---:|---:|---:|---:|---:|
| 65536 | 73728 | 108 | 192 | 54 | 66896 |
| 73728 | 82944 | 81 | 128 | 36 | 53760 |
| 82944 | 98304 | 54 | 96 | 27 | 53760 |
| 98304 | 110592 | 32 | 54 | 16 | 26624 |
| 110592 | 124416 | 24 | 36 | 12 | 20736 |
| 124416 | 131072 | 16 | 24 | 8 | 4437 |

SieveGrid splits a into blocks of eight and b into classes modulo 12. It transports the necessary conditions to each initial residue, including the cutoff at 82944 by monotonicity. SieveRun verifies every block by kernel reduction. The direct compilation took 66.33 seconds on this shared host and the final bridge took 4.55 seconds. See logs/sieveRun.log and logs/sieve16.log. The optional script scripts/sieve_blocks.py emits the integer index splits.

SieveFilter first tests M = (n−1)(n+1). For squarefree Q and powerful M, gcd(M,Q)² divides M. This is a single divisibility test against the product of the primes up to 509. The next two tests use the cover at k = 10000 on each neighbor. Replacing P with P³ extends the same proof to the remaining inputs. The separate integer diagnostic scripts/sieve16.py counts 226213 pairs. The first filter excludes 199381. The ordinary cover test on the left excludes 25434, then the right excludes 1393. The larger cover finishes the last 4 on the left and 1 on the right. See logs/sieve16python.log.

**Sieve.conditional16** still needs Score.Comparison and FilteredCensus (2^16). The remaining unfiltered count is 6116448 reduced forms versus 135003348 in the initial loop, a 95.469% decrease. These counts precede the squarefree and primitive tests and do not count CPU work or prove coverage. See scripts/sieve_counts.py and logs/sieve_counts.log.

## Variable height after the sieve

SieveTight proves nb³ < 2^e, with e starting at 113. Subtract 1 when b is odd, 10 when 3 divides b, 1 when b ≥ 32 and another 1 when b ≥ 32768. The deductions are cumulative. They follow from the same logarithmic budget, using the fact that an odd b precludes an exponent of 3 at 2 and a multiple of 3 in b forces a positive exponent at 3. SieveFine replaces the fixed long-side limit by (2^e−1) div b³ + 1. It further proves A ≤ 295 via 3A² ≤ 4b. Its conditionalFine theorem requires Score.Comparison and FineCensus (2^16).

## The interval from 2¹⁵ to 2¹⁶

Sieve15Limits proves the following strict upper bounds for a. The first three thresholds refer to the exponent of 2 in n when 3 ∤ n. The fourth applies when 3 ∣ n.

| b from | b below | exponent 2 | exponent 3 | higher | 3 divides n | pairs |
|---:|---:|---:|---:|---:|---:|---:|
| 32768 | 36864 | 972 | 1458 | 432 | 48 | 300412 |
| 36864 | 41472 | 648 | 1024 | 324 | 32 | 235008 |
| 41472 | 49152 | 486 | 729 | 216 | 24 | 277760 |
| 49152 | 55296 | 288 | 432 | 128 | 12 | 124928 |
| 55296 | 62208 | 192 | 288 | 96 | 9 | 97344 |
| 62208 | 65536 | 128 | 216 | 64 | 6 | 30513 |

Here e ≤ 111 and b³ ≥ 2⁴⁵, so n < 2⁶⁶ and n+1 ≤ 2⁶⁶ ≤ 10000⁵. The same cover suffices. Sieve15Base sets up the modified residue gates and Sieve15Run0 through Sieve15Run5 check them in sequence. The six direct single-thread Lean compilations took 240.48 seconds in total on this shared host. See logs/sieve15Run*.log. The separate Python diagnostic scripts/sieve15.py reports 1065965 pairs. The height check excludes 10079, the first gcd filter 950284, the next two cover tests 100378 and 5202, and the larger cover the last 22. See logs/sieve15python.log. The optional emitters are scripts/sieve15blocks.py and scripts/sieve15limits.py.

**Sieve.conditional15** needs Score.Comparison and FineCensus (2^15). The unfiltered count falls to 2192051 reduced forms, a 98.376% decrease from the initial loop. See logs/sieve_counts.log. The next interval 2¹⁴ ≤ b < 2¹⁵ would add about 4375836 pairs at the exploratory thresholds in scripts/sieve_cost.py. Those thresholds for the next interval are unproved and are unused in Lean.

## Testing all forms at fixed b

Erdos364.Sieve.Batch.recover in SieveBatch uses the norm of t²s³. With y its imaginary coordinate and n+1 = c²d³, the real-coordinate equation gives b y² = A¹² n. If b³ divides n, write n = b³ q. Then y² = (A⁶b)² q. Divisibility of squares gives A⁶b ∣ y, so q = a² for an integer a. This argument assumes b and A positive. It applies to every X and requires no squarefree hypothesis.

The scan function enumerates a from 1 to ⌊√((limit b − 1)/b³)⌋, retaining 4 ∣ a²b³. SieveBatchProduct verifies a squarefree cover P through 12000. SieveBatchFilter checks gcd(m,P)² ∣ m for m = a²b³+1 and applies the rough power tests with P and then P³. These checks concern only the right neighbor, so they suffice for FineRow with its original conclusion. Kernel soundness does not depend on Python, and a failed check cannot prove a row.

Two test rows share A = 207 and X = 103. They have C = 208 and 209 and therefore b = 32447 and 32654. SieveBatchBench checks both original pair certificates. SieveBatchTest checks both b for all positive A and all X, covering 308 unfiltered rows. Compilation took 48.47 seconds for the original pair certificates and 7.77 seconds for the fixed-b test with dependencies already built. User CPU times were 20.70 and 1.98 seconds. The once-only cover compilation took 13.93 seconds. See logs/sieveBatch*.log. These timings on a shared host include Lean startup and are not reliable wall-clock projections.

SieveBatchRun proves all 32 values 32736 ≤ b < 32768 in a single kernel check. Batch.restore reduces FineCensus (2^15) to FineCensus 32736. This block covers 3156 unfiltered rows. The 28973 arithmetic tests took 43.89 seconds of wall time and 12.88 seconds of user CPU time in a single-threaded compilation. See scripts/sieve_bulk.py for the diagnostic and optional product emitter.

The cost grows quickly as b decreases. Restricting to squarefree b, the interval 16384 ≤ b < 32768 would require 26366680 tests, while 1024 ≤ b < 2048 would require 6702144811. At b = 1 the method would require 36028797018963967 tests. These are counts before the gcd test, with the parity gate applied. The scan is intended for large b only.

## Asymmetric short-vector cutoffs

For smaller b, SieveWeighted gives a general alternative to pair. It checks the same two determinant certificates and then the two short-vector cones. Every candidate failing the allowed predicate has an odd c, d ≡ 1 mod 4, and both c and d coprime to b. When b is even, d ≡ 1 mod 8. Weighted.gates proves the restrictions from b³ ∣ n and 4 ∣ n alone. No assumptions on the other neighbor are needed.

A cutoff T for short c can be freely chosen. If c exceeds T then d is bounded by the integer cube root of ⌊limit b / (T+1)²⌋. Weighted.sound checks both branches and proves FineRow at the given form. The cutoff does not require an optimality argument.

The diagnostic scripts/sieve_weighted.py compares the two preceding test rows. The original checker visited 8667 and 11672 long-side nodes. The residue gates at nearly balanced cutoffs reduce these to 5304 and 7646. Choosing T = 1300 and T = 1000 reduces them further to 3114 and 2621. These two cutoffs are chosen from a grid of trials. The script counts visits for performance analysis only.

SieveWeightedTest verifies the two chosen cutoffs in Lean and proves Weighted.rows. Its separate compilation took 7.70 user CPU seconds versus 20.70 for SieveBatchBench. Total elapsed time was 88.95 seconds under much heavier machine load, so this test showed reduced nodes and user CPU time only. It gives no basis to claim that the complete small-b search is feasible.

## The square center

The following statements are in Erdos364.Sieve.Square. SieveSquareBridge.lean provides two separate interfaces.

* noSquare takes Score.FrameEstimate, Head T and Tail T at the **same** T. It proves NoSquare, meaning that no a has Triple (a²).
* conditional takes Score.Comparison, NoSquare and Others (2^15). Others only considers a center n = a²b³ with its canonical squarefree b strictly between 1 and the cutoff. It makes no demand on the stronger FineRow statement at b = 1.

For the square center a² we have 1 < a and 2 ∣ a. Thus the two positive odd factors a−1 and a+1 of a²−1 are coprime, and both are powerful. Write

    a−1 = u²v³,    a+1 = w²z³

with v,z squarefree. Case records the two representations together with the conditions on a. The score budget in SieveScore, for b = 1, gives the following strict bound on a.

| residue | 3 ∤ a | 3 ∣ a |
|---|---:|---:|
| a ≡ 2 mod 4 | 2⁵⁶ | 2⁵¹ |
| a ≡ 0 mod 4 | 2⁵⁵ | 2⁵⁰ |

Indeed the exponent of 2 in a² is even, and can equal 2 only in the first row. Violation of any bound already implies log(a²) ≥ 27.4. If 3 ∤ a then a ≡ ±1 modulo 9. The proof of extract uses no finite computation about consecutive odd powerful pairs.

### Head T

When both v,z ≤ T we solve z³w² − v³u² = 2. Coprimality forces gcd(v,z)=1. The residues of odd squares modulo 8 give z ≡ v+2. Also 2z is a square modulo v and −2v is a square modulo z. The roots are wz² and uv². SieveSquareGrid verifies four classes of v modulo 8. Each table walks its entire class in increments of 8. Every skipped modulus has a witness f > 1 with f² dividing it. Each other mask must contain every square residue. Thus an oversize mask remains sound. The mask generator is scripts/sieve_head.py.

SievePQA checks continued-fraction jumps with natural numbers. For F(j,k)=Aj²+2Pjk−Ck² with A,C>0 a proposed r>0 must satisfy Cr ≥ P and U=F(1,r)>0. In the region k ≤ rj the identity

    r F(j,k) = kj U + (rj−k)(Aj+Crk)

excludes target −2. For target 2 and j≥2 the right side is at least 2rj, again impossible. For j=1, k<r it is at least r+(r−k)rk, forcing k=1. Consequently only (1,1) and (1,r) need direct testing. In the remaining region k=rj+l with l>0, exchange the variables and reverse the sign of the target. The new coefficients are C, Cr−P, U, and the coefficients of u change from x,y to y,x+ry. The search stops when x+y exceeds ⌊√((2⁵⁶−2)/v³)⌋. The value ⌊√(v³z³)⌋ merely suggests jumps. A failed jump or exhausted fuel always fails the check. For any odd u giving a hit, a prime witness must occur exactly once in a²+1. The largest witness, 41387713, has a Lucas certificate.

SieveSquareTest proves Head 64 by direct odd residue classes. SieveSquare128 proves Head 128 with the additional masks. The axioms of both are propext, Classical.choice and Quot.sound. The latter check took 16.96 wall seconds and 3.57 user CPU seconds, including module startup. The exact Python diagnostic scripts/sieve_small.py measured 221 pairs after the masks and 2734 jumps for T = 128. At T = 512 it measured 2762 pairs and 29331 jumps. In both cases there were eight distinct values of a. The smaller range was the first direct test. The unified replay below now covers both ranges.

### Tail T

When v>T or z>T, choose either large kernel and write a = u²v³+1 or a = u²v³−1 using the notation u,v for the chosen side. The odd coefficient is at most ⌊√(2⁵⁶/(T+1)³)⌋. SieveSquareTail groups the large kernel modulo 36, skipping even values and multiples of 9. Each class determines the applicable bound on a and whether the condition at 3 holds. The integer cube root gives the last kernel of the class. Each surviving input requires a rejection of the opposite factor a±1 or of a²+1. The general lemma tail_of_both accepts any sound rejection function on the opposite factor.

The cost table counts only admissible inputs to this last test. It includes both choices of side even if an input occurs twice. The diagnostic sums progression lengths using integer roots without checking these millions of values.

| T | a = u²v³+1 | a = u²v³−1 | total |
|---:|---:|---:|---:|
| 1024 | 1874328 | 1873271 | 3747599 |
| 2048 | 1289594 | 1289642 | 2579236 |
| 4096 | 875639 | 875680 | 1751319 |
| 8192 | 583091 | 583133 | 1166224 |

One preliminary estimate considered a split at T = 2048. Scaling the observed jump count at T = 512 by 16 suggests about 470000 jumps before any improvement from the smaller denominator bounds. The actual cost also includes mask verification and the tail. At the previous large-b sieve rates, million-input batches can take several minutes even without contention. No full run at this split has been attempted.

SieveSquareTailTest proves Tail 409600 using Batch.reject. This verifies the terminal kernel range of 726 inputs and exercises the divisibility, progression and cube-root bounds. Its axiom audit and the audit of Square.conditional both give only propext, Classical.choice and Quot.sound. These two preliminary proofs alone do not meet. The unified partition below closes the gap.

## Further diagnostics for the smallest kernels

These measurements are exploratory. No other statement above assumes their correctness.

**Joint cones.** scripts/sieve_joint.py compares two traversals of the primitive vector pairs for b = 1, 2, 3. The reduced primitive forms in these cases have A = 1 and X = 0. For b = 3 the only other possible geometry, A = C = 2 and X = 1, fails primitivity. Conjugating both vectors reduces t to a quadrant. At b = 1 one can additionally rotate t by i, changing only the sign of the real part, and use an octant.

The joint traversal keeps an open cone or one primitive ray on each side. A cone with rays u,v has the least possible norm at u+v when the dot product is nonnegative. If the product of the two least norms to their respective powers exceeds the height, discard the rectangle. Test all mixed real parts Re(tᵢtⱼsₖsₗsₘ). If they have a common weak sign, the sum of their absolute values without multiplicities is a lower bound. Zero throughout excludes the target as well. Otherwise split the wider cone into two open cones and the mediant ray. The angular comparison is only a scheduling rule.

At height 2⁴⁶ the baseline and joint node counts respectively were 19043 and 11262 for b = 1, 19255 and 12588 for b = 2, and 11055 and 8310 for b = 3. The sets of returned centers agreed at each sampled height from 2²⁰ to 2⁴⁶. A mixed node is more expensive than a single-sided node. These savings alone do not yield a practical complete Lean search.

**Frequency choice.** scripts/sieve_spectrum.py evaluates the local and archimedean expressions of Section 15 of reference/emw.tex with a frequency interval [3/(8t),t]. A floating-point grid from 1.5001 to 2.5000 gives its smallest modeled v₂ = 2 exponent near t = 1.7671, dropping from 110.848 to 110.566. For v₂ = 3 it drops from 112.144 to 111.821 near t = 1.7693. This comparison does not verify the separate hypotheses of the spectral inequality outside the two published intervals. In particular it gives no new rigorous height cutoff. Even if achieved, the change in the fifth-root threshold would be under five percent.

## Unified square-center partition

The chosen split is T = 2816. In the pilot model (scripts/sieve_partition_cost.py, logs/sievePartitionCost.log), T = 2560 and 2816 were within roughly one percent. The model uses sampled PQA path lengths and two endpoint timings per algorithm, so the comparison is approximate. The selected T has verified endpoint pilots on the same partition as the full run. It is not claimed to be a global optimum.

For the head, SieveSquareBlocks joins ordered lists by checking both the starting modulus and the next modulus after the last row. A Bundle records a step size of eight and the verified walk. Each of the four classes has 22 blocks of 16 rows. The four ordered pairs of classes each require a 22 by 22 grid, giving 1936 cross checks. The square masks now require only the residues from zero through half the modulus, since i and m−i have equal squares modulo m.

For the tail, index every triple of odd coefficient, choice of side and residue by a single integer r. The coefficient is 2⌊r/72⌋+1, the first half of each group of 72 uses a−1 and the second uses a+1. The initial kernel is T+1+(r mod 36). Each lane checks its full arithmetic progression. The lot_join theorem combines adjoining half-open intervals, and tail_of_lot checks the exact final endpoint. Here 64656 lanes give 2162143 arithmetic inputs in 194 lots. The opposite factor is less than or equal to 2⁵⁶, so a cover through 2400 suffices. For faster cube-root bounds, spanLen rejects an empty lane immediately. Otherwise it tests a bounded Newton iteration starting near the answer. Both neighboring cubes are checked and the exact general definition is used on failure.

The modules SieveSquareChunk00 through SieveSquareChunk20 are generated by scripts/sieve_run.py, which uses scripts/sieve_partition.py. The script checks that existing sources agree with the emitter. It runs a single low-priority Lean process at a time and records successful module digests and resource use in logs/sieveSquareChunk*.json. A restart reuses a module only when its source and predecessor chain, Lean version and compiled file match the recorded digests. The lock in logs prevents a second local replay. The combined status is in logs/sieveSquareRun.log. The plan and the partition endpoints are in logs/sieveSquarePlan.json. To resume in a shell with the project toolchain active, source scripts/env.sh inside the project and run python3 scripts/sieve_run.py.

The endpoint pilot checks two head tiles and the first and final lots only. SieveSquareDemo checks the joining proofs on a complete miniature head at 64 and a separate terminal tail at 409600. These checks are distinct from the unified replay. The unified replay completed successfully on all 21 modules. SieveSquareChunk20 proves Square.Complete.tail and Square.Complete.squares, with the latter giving NoSquare under Score.FrameEstimate. The head, tail and combined statements all use only propext, Classical.choice and Quot.sound. The sum of the module records is 2416.273 wall seconds, 1101.38 user CPU seconds and 293.53 system CPU seconds. The peak recorded resident size of a single process was 2655731712 bytes. Other work was running concurrently on this machine, and some interleaved tests delayed the serial runner.

## A single rational approximation for a quadratic row

SieveApprox.lean proves Approx.sound. Put K = b³, L = d³ and let H bound Lc². For a proposed coprime fraction r/s, set

    E = Ls²−Kr²,    e = |E|.

The rejection test requires E ≠ 1 and H e² < L max(Kr−s²,0)². For positive c this forces ec+s² < Kr. If Lc²−Ka² = 1 then

    K(as−rc)(as+rc) = E c²−s².

Its right side has absolute value at most ec²+s², which is strictly less than Krc even at c = 1. If as and rc were distinct, the left side would have absolute value at least Krc. Thus as = rc. The equation implies a,c are coprime. Positivity and coprimality of the two pairs give a = r and c = s, contrary to E ≠ 1. The Lean implementation compares differences of squares entirely in natural numbers. It requires no verification that the supplied fraction is a continued fraction convergent, or even that it was generated by a particular algorithm.

The optional continued-fraction generator scripts/sieve_approx.py uses the exact irrational √(KL)/K and integer arithmetic. For b = 2, d runs through 1 modulo 8 up to 2²⁴, giving 2097152 rows before further filters. All 5120 random samples on the five dyadic intervals from 2¹⁹ to 2²⁴ pass. At b = 3, d runs through 1 modulo 12 up to 2²⁰, giving 87382 rows. All 3072 samples on the three dyadic intervals from 2¹⁷ to 2²⁰ pass. These are proposed limits for a hybrid search. The lowest sampled dyadic intervals have substantially lower pass rates. See logs/sieveApproxSample.log. Failed approximations would require another argument, such as a PQA path.

SieveApproxRows proves that r = 0 is always rejected as a witness. For K = 7, L = 8, H = 8 there is a true solution a = c = 1, and no fraction can exclude the row. The examples include successes at E = −1, 0, 2 and failures for a zero denominator or a nonprimitive pair. SieveApproxTest verifies the last 128 consecutive rows on each progression by decide +kernel. These are 256 actual row exclusions. The sample module took 1.59 seconds of user CPU and 10.77 seconds wall time including imports, with significant competing workload. The exclusion lemma uses propext and Quot.sound. Both block theorems use only propext, Classical.choice and Quot.sound.

## Short vectors and cubic sectors

For the principal forms with b = 2 or 3 write t = x + y√(−b) and s = r + u√(−b). The equation is Re(t²s³) = ±1. When d = N(s) > T the norm c = N(t) is at most ⌊√(H/(T+1)³)⌋. Conjugate simultaneously and negate t if needed to reduce to the first quadrant. Consider nonaxis primitive vectors with c coprime to 2b. For b = 3, c ≡ 1 modulo 3 and c²d³ ≡ 1 modulo 27 imply c ≡ 1 modulo 9. In fact d ≡ 1 modulo 3, so d³ ≡ 1 modulo 9.

Since y is invertible modulo c and x² ≡ −by², the equation reduces to 2x²(r+xu/y)³ ≡ ±1 modulo c. Consequently 4x is a cube modulo c, by squaring this relation and cancelling x³. The generator tests the necessary Euler criterion at every prime p ≡ 1 modulo 3 dividing c.

scripts/sieve_cubic.py uses inclusion-exclusion on the gcd to count the nonaxis vectors before testing cube residues. It also samples the effect of the residue test and estimates the cost of sign-normalized sector walks. The test is an exploratory calculation. It does not certify either count in Lean.

| b | T | maximum c | nonaxis vectors | cube test sample | ordinary nodes on survivors | jumps |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 16777216 | 524287 | 118008 | 214/400 | 58324 | 7170 |
| 3 | 1048576 | 403596 | 18543 | 65/400 | 17378 | 1788 |

### A single fraction for a cubic sector

Use successive rays (1,0), (1,1), (0,1), (−1,1), (−1,0) to define four open sectors on the s side. Basis coordinates x,y in a sector are positive integers. The rays themselves require separate handling. If both rays are u,v, the height and nonnegative dot product bound x and y individually. The lower bound d > T implies

    x²+y² ≥ N = ⌊T / (2(b+1))⌋

by the triangle inequality for the squared norm. Expand the real part in these coordinates. When the coefficients do not have a common sign, swap the two variables or change the overall sign as needed to seek

    F(x,y) = A x³ + 3B x²y + 3C xy² − D y³,

with A,D positive and B nonnegative. The sign of C is unrestricted. Take a positive coprime pair r,s, put e = |F(r,s)| and P = A r² + 3B r s. The main identity is

    F(x,y) r s² − F(r,s) x y²
      = (x s − r y) (A x² r s + P x y + D y² s²).

For |F(x,y)| = 1 and 0 < x ≤ X, 0 < y ≤ Y the absolute value on the left is at most r s² + e x y². Any one of the following conditions makes this strictly smaller than the final factor on the right.

1. r ≤ D and eY ≤ P.
2. s ≤ A and eXY < PX + D s²Y.
3. r s² < min(A r s, D s²) N and eY ≤ P.
4. B,C > 0 and either D Y < 3C or D Y e ≤ 3C(D−r)s².

In the fourth case 3Cx < Dy follows from F ≤ 1, since otherwise the first two terms already give more than one. Hence either there is no solution or ex ≤ (D−r)s². In each case the determinant must vanish and primitivity forces x = r, y = s. Thus e ≠ 1 excludes all primitive solutions in the sector.

In scripts/sieve_cubic_approx.py the four tests or their reversed versions cover all mixed sectors in samples of 1024 vectors for each of b = 2 and b = 3 after the cube test. The other 2048 of the 8192 sectors have coefficients of a common sign. Before the last condition was added, two sectors of the b = 3 vector (26,15) failed to find a witness. See logs/sieveCubicApproxFinal.log. The scope of this trial is arithmetic on sampled cones. Neither the passage to all principal forms nor complete coverage of all vectors follows from the trial.

SieveCubicApprox proves the determinant identity and the four conditions together in CubicApprox.sound. It checks concrete numerical examples of the first three conditions and both edge cases above, as well as the failure of a witness with e = 1. Its axiom audit gives only propext, Classical.choice and Quot.sound. The lemma takes positive primitive solution and witness coordinates as natural numbers and integer form coefficients. It is independent of the mechanism for selecting rays.

## Tighter interval certificates for small d

SieveApproxBand refines the original quadratic test using the exact minimum gap between consecutive squares. For unequal nonnegative integers x,y the absolute difference of their squares is at least 2y−1, by comparing with the predecessor or successor of y. Thus for m ≤ c ≤ M with 0 < m, the sufficient condition is now

    e M m + s² + K < 2 K r m.

It implies e c² + s² + K < 2 K r c. Taking x = as and y = rc in the gap bound, the same determinant argument forces a = r, c = s. If E = 1 and m ≤ s ≤ M the verifier requires a separate certificate for the genuine solution. Band.chain_sound checks that the intervals begin at the prescribed minimum and cover the maximum, with each next interval starting at M+1. The procedure is sound for arbitrary supplied intervals even if some are empty.

The new test uses the updated height H = ⌊(2^j−1)/b³⌋ + 1, with j = 109 at b = 2 and j = 98 at b = 3. The earlier figures for single fractions and cubic sectors use the previous, larger bounds. The new sample program scripts/sieve_approx_band.py finds no uncovered rows in the exact squarefree samples in logs/sieveApproxBandSample.log. The sampled rows other than d = 1 use at most five intervals each.

For d = 1 the minimum c is 3 at b = 2 and 6 at b = 3. SieveApproxUnit checks the following partitions by kernel computation.

| b | minimum c | maximum c | intervals | true solutions |
|---:|---:|---:|---:|---:|
| 2 | 3 | 9007199254740992 | 21 | 21 |
| 3 | 6 | 108339769049360 | 11 | 8 |

Every true solution fails the necessary congruence n ≡ 0 modulo 4 or admits a prime which divides n−1 exactly once. The list contains eleven primes. The largest, 13325427460799, is verified with Lucas.certify. The generator scripts/sieve_unit.py uses scripts/sieve_lucas.py for the untrusted factorization and witness search. Theorems Band.Unit.dOne2 and dOne3 use only propext, Classical.choice and Quot.sound. Together the two checks took 5.86 user CPU seconds, including imports.

### Packed fractions

SieveApproxPackedTest repeats the original two 128-row blocks using 96 bits per fraction. The low 64 bits encode the numerator. The high 32 bits encode the denominator. The measured 1.04 user CPU seconds for the packed test versus 1.59 seconds with lists include module startup and were obtained under changing system load. They are not a throughput estimate for an entire census.

SieveApproxStream accepts wider pairs of two 64-bit fields per fraction. It proposes M = ⌊(2Krm−s²−K−1)/(e m)⌋, still checking the original strict inequality. It advances to the next d only once H < d³(M+1)². The last step must take the base past the given final d. The data need not be trusted for either the row count or the interval endpoints. For b = 2 the first 64 rows after d = 1 use 218 fractions. For b = 3 they use 165. These blocks also include nonsquarefree d. In particular d = 9 at b = 2 admits a = 1372105 and c = 143737, but 103 divides 8a²−1 exactly once. Both blocks have passed the kernel computation.

### Pruning and combining blocks

SieveApproxSkip.noRoot_sound verifies each prime p in a proposed product P. A prime p with no root of K i²+1 modulo p cannot divide d. Hence gcd(d,P) must be 1. The current SieveApproxStreamTest runs the preceding two blocks again with this filter. At b = 2 it skips 23 of 64 rows, leaving 143 fractions. At b = 3 it skips 21 of 64, leaving 114 fractions. The two complete prefixes include d = 1. Theorems Band.Pilot.head2 and head3 cover every d up to and including 520 and 780, respectively, under the stated integer height bounds and Triple condition. Both proofs have only propext, Classical.choice and Quot.sound as axioms.

For arbitrary b, K = b³ implies gcd(d,b) = 1. In addition, (cd²)² = (K a²+1)d, so d is a square modulo b. A bit mask containing every square residue can be checked once for the modulus b. Function bad combines these two tests and the product P. The verifier consumes one step and no fraction for a skipped row. A certificate can use any sound skip predicate.

### The first general head

SieveApproxGeneral defines GenericHead b T. It excludes a triple with representations n = a²b³ and n+1 = c²d³, n+1 ≤ Mid.limit b, and d ≤ T. The initial row d = 1 may begin with m = ⌊√(b³)⌋+1 as a is positive. The allowed progression for d is 1 modulo 4, 8, 12 or 24, according to divisibility by 2 and 3 of b. For any such step dividing n the relevant finite residue check infers d ≡ 1 from c²d³ ≡ 1. Neither d nor c is required to be squarefree by the underlying Block lemmas.

For b = 257, T = 131072 the command below emits SieveHead257.lean.

    python3 scripts/sieve_generic.py --rows 32768 --width 256 --name Head257

The 32768 rows include 13704 skipped by the product P, another 9174 skipped by the square mask and 73 eliminated by gcd(d,b). There are 9754 one-fraction rows, 62 two-fraction rows and a single three-fraction row. Of the 9881 fractions none needs a true-solution check. The largest numerator and denominator have 30 and 42 bits respectively. Head257.checked is a complete GenericHead 257 131072. Its audit gives propext, Classical.choice and Quot.sound. Checking the resulting file of 368626 bytes took 60.33 user seconds, 16.30 system seconds, 32.92 wall seconds and a maximum resident size of 2282946560 bytes. This was a single Lean process. Despite the environment setting LEAN_NUM_THREADS=1 its CPU totals indicate several threads ran concurrently, so subsequent runs request the thread limit explicitly with lean -j1.

For a rough size model, scripts/sieve_head_size.py counts progression lengths for each squarefree b with T = ⌊Mid.limit(b)^(1/5)⌋. In the range 64 ≤ b < 16384, the 9923 choices of b yield 30109479 rows. The product of local densities predicts approximately 5057000 surviving rows. This is an estimate for this particular choice of T. Full-interval square tables for every b would require 81610797 residue tests. Reusing tables of prime divisors addresses this cost.

SieveApproxMasks verifies square tables from zero through half each prime, by the symmetry of x and p−x. The same table serves two purposes. For p dividing b, d must be a square modulo p. For p dividing d, (b²a)² ≡ −b modulo p, so a missing bit at −b puts p into the product P. The two deductions only require a table containing all squares. Extra bits cannot produce an unsound exclusion.

### Batches of consecutive b

Band.threshold in SieveThreshold.lean takes the smallest positive multiple of 24 whose fifth power is at least Mid.limit b. It evaluates 24 times one more than the integer quotient by 24 of ⌊(Mid.limit b − 1)^(1/5)⌋. All four admissible step sizes divide this threshold.

SieveApproxBatch accepts a list of pairs of step budget and data word. One pair verifies 256 rows, except that the last pair of a group may be shorter. Each row still takes a checked collection of bands. Groups have at most 2048 rows, and Band.join proves that successive groups cover a contiguous interval in the progression. The generator scripts/sieve_heads.py defaults to 258 ≤ b < 270. It handles nonsquarefree values with an explicit square divisor. The following counts are extracted from logs/sieveHeads258Data.log.

| b | threshold | original rows | fractions |
|---:|---:|---:|---:|
| 258 | 28416 | 1184 | 304 |
| 259 | 98664 | 24666 | 2842 |
| 262 | 112536 | 14067 | 2333 |
| 263 | 97752 | 24438 | 6566 |
| 265 | 97296 | 24324 | 2120 |
| 266 | 111528 | 13941 | 2188 |
| 267 | 24216 | 2018 | 437 |
| 269 | 96432 | 24108 | 8821 |

Among 128746 rows the generator classified 59107 by the prime product, 40770 more by the square tables and 3471 more by common factors. Of the 25398 surviving rows 25192 need a single approximation, 199 use two and 7 use three. These counts describe an ordering of the filters used by the generator. The formal verifier may apply the same filters in a different order. The theorem Heads258.checked handles every squarefree b in this interval. Its axiom audit gives propext, Classical.choice and Quot.sound. Lean with -j1 took 265.15 wall seconds, 85.09 user CPU seconds and 35.07 system seconds to check SieveHeads258.lean, with other workers active.

### Compact single-band blocks

SieveApproxCompact selects the shorter proof when a single fraction suffices for every surviving row in a 256-row block. The input specifies the two bit widths per block. A zero numerator width selects the general multiple-band verifier. Otherwise the kernel extracts each pair with shifts and masks. The entire row is covered by checking

    H e² < L max(2Kr−s²−K,0)².

Taking m = 1 and M = c gives the sharp gap inequality above. The fast path also checks the gcd of r,s and handles E = 1 by requiring a genuine rejection at r. It can accept any bit widths, since decoded fractions have to pass the arithmetic checks independently. The single-b comparison SieveHeads258Small and SieveHeads258Compact can be generated with --hi 259 --suffix Small and --hi 259 --compact --suffix Compact. Both prove the same GenericHead, with only propext, Classical.choice and Quot.sound. Their respective source sizes are 16579 and 11629 bytes.

The compact family 270 ≤ b < 300 comprises three ten-value subintervals. In the 259940 progression rows, the generator classifies 123519 by the prime product, 78611 by the square tables and 5647 by overlap with b. The remaining 52163 rows use 52610 fractions. The fast path handles 255588 progression rows including skips and 51132 fractions averaging 48.39 bits each. The three generated data modules occupy 763669 bytes in total. Their input counts are recorded in logs/sieveHeads270PartData.log, logs/sieveHeads280PartData.log and logs/sieveHeads290PartData.log.

For future serial replays the script scripts/sieve_heads_run.py accepts a lower and upper endpoint, exclusive at the upper endpoint. With 270 300 it uses the same three submodules and the final merger. The startup assumes compiled SieveThreshold and SieveApproxCompact modules in the project build tree. The script compares generated sources before reuse, runs lean -j1 with a single process at niceness 15, and saves the Lean version and hashes of the source, direct compiled dependencies and resulting module. A missing completion record forces a fresh check. The initial checks used the same generation and explicit serial Lean commands before the replay script was added.

The three subinterval theorems and Heads270.checked have now passed kernel verification. Each uses only propext, Classical.choice and Quot.sound. Summing the three checks and their merger gives 299.68 wall seconds, 159.46 user CPU seconds, and 36.18 system seconds. Under the same 24-grid threshold, scripts/sieve_head_model.py counts 12570456 rows for 2308 squarefree values of b from 300 through 4095. The 3.45 wall hours and 2.12 user CPU hours estimated from the first three compressed data modules exclude final mergers and changes in machine load.

### Genuine hits and the 300–4095 replay

SieveApproxExceptions proves two full singleton blocks in which the Pell equation has an actual solution. The generator scripts/sieve_exceptions.py puts each special index between the adjoining ordinary blocks. It uses the following data, recomputing the other bands for both rows as well.

| b | d | a | c | prime dividing n−1 exactly once |
|---:|---:|---:|---:|---:|
| 430 | 1 | 321 | 2862251 | 151 |
| 1022 | 57 | 388918 | 29527189 | 75659 |

The first prime is checked directly and the second has a Lucas certificate. The entire head at each of b = 430 and b = 1022 has also been verified independently in SieveHeads430Solo and SieveHeads1022Solo with thresholds 83616 and 49728. The corresponding generator arguments are --lo 430 --hi 431 --compact --suffix Solo and --lo 1022 --hi 1023 --compact --suffix Solo. The singleton and solo proofs each depend only on propext, Classical.choice and Quot.sound.

The general replay starts in a shell with the project toolchain and LEAN_PATH active.

    python3 scripts/sieve_heads_all.py

It uses 100-value groups from 300 to 4000 and a final group from 4000 to 4096. A group with lower endpoint L and upper endpoint U has final module JSP300.SieveHeads{L}. Every final theorem has the following interface, with L and U instantiated by numerals.

    Erdos364.Sieve.Approx.Band.Heads{L}.checked
      {b : ℕ} (hl : L ≤ b) (hu : b < U) (hs : Squarefree b) :
      GenericHead b (threshold b)

Internal modules have the suffix Part. The stride increases from 10 to 20 at 600, to 25 at 1800 and to 50 at 3000. The extended generator supports the two known exceptional rows without changing the interface. The same invocation resumes from verified per-module hashes. A subrange may be selected with --start and --stop at group boundaries. A failed group is recorded and no final proof for that group is claimed. All 38 merged modules and 160 internal modules for 300 ≤ b < 4096 passed the direct single-threaded Lean check. The successful module checks consumed 3825.55 user CPU seconds and 793.43 system CPU seconds in total. The sum of elapsed times for these checks was 7170.33 seconds on a shared machine. These figures omit the interrupted run discussed below, source generation and the separate checks of the prerequisite modules.

There are 12570456 progression positions over 2308 squarefree values of b in this interval. The prime product eliminated 6052062 positions, the square masks another 3966634, and common factors with b another 241895. After setting aside the two explicit exceptions there are 2297047 single-fraction positions, 12774 with two fractions and 42 with three. These consume 2322721 fractions. The compact path processes 11977519 progression positions including rows skipped by the local arithmetic filters. The counts are diagnostics derived from the generated data. The verified conclusions are the 38 interval theorems, each with dependencies propext, Classical.choice and Quot.sound. See [the replay instructions](scripts/README-heads.md) for the scripts, checks and logs.

The first run at 300 through 309 exposed a performance issue in the progression proof. For odd b divisible by 3, a generic divisibility tactic was proving 12 ∣ n from 4 ∣ n and b³ ∣ n with a large coefficient. Profiling a subsequent run showed sustained time in construction of the arithmetic justification. For newer modules, the generator first deduces 3 ∣ n by transitivity and combines it with 4 ∣ n by coprimality. For the other step sizes a given divisibility or direct transitivity suffices. In the 320 through 329 group the original process was interrupted after 141.49 wall seconds with 77.35 user seconds consumed. With the same input rows and the direct divisibility proof, replay succeeded in 47.57 wall seconds using 21.80 user seconds. The previously completed groups were reused by digest. Runtime projections based on the older implementation are correspondingly conservative, subject to machine load.

A separate Python preflight with scripts/sieve_head_trial.py for 64 ≤ b < 257 counted 2761669 rows for 118 squarefree values of b. The prime product removed 1322699 rows, the square masks an additional 807889 and nontrivial common factors another 71880. Of the 559201 surviving rows, 553363 use one fraction, 5636 use two, 186 use three and 16 use four. There were no actual hits and no generation failures. These numbers alone give no Lean theorem for this interval.

For the lower interval scripts/sieve_heads_low.py groups the preflight rows into 64 ≤ b < 128 and 128 ≤ b < 257, with strides 4 and 6. The final interfaces are Heads64.checked and Heads128.checked in the same namespace. The 38 internal modules and both merged modules passed the Lean check. Their total elapsed time was 1012.22 seconds with 669.77 seconds of user CPU and 113.18 seconds of system CPU. The low-interval runner shares the replay lock with the upper intervals. It can wait for another process by its local process id via --after. This argument is optional and does not affect any of the certificates.

Together the head theorems from 64 through 4095 cover 2452 squarefree values of b and 15753579 progression positions. For b = 257 use Head257.checked with the fixed threshold 131072. For all other values use the corresponding Heads theorem and Band.threshold. These are exclusions for the small-d part under the stated height hypothesis. Separate arguments must handle larger d. The per-interval counts can be reproduced with scripts/sieve_heads_audit.py after a successful direct replay.
