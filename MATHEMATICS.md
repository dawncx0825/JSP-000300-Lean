# Mathematical reductions

The exact target quantifies over natural starts, including zero. Nat.Full uses primeFactors, so 0 and 1 are powerful. Each residue-2 number modulo 4 fails at the prime 2. This excludes starts 0 and 1 and forces a triple's center n to be a multiple of 4. For n positive, take n = t²b with b squarefree. If p divides b, its multiplicity in n is at least two, so it divides t. Thus b divides t, giving n = a²b³. Reducing every valuation modulo two recovers b, hence also a. For example 32 has a = b = 2.

## Quantitative reduction

Write n+1 = c²d³. In this notation d is the successor's squarefree part. The progression step is always one. The paper's Theorem 15.3 implies a bound on log W, since the simple-prime products for n and (n−1)(n+1) both equal one. Every prime in b occurs at least three times, so log(nb³) ≤ log W. The Lean proof in Height uses a lower bound of 0.1717 for the slope and log 2 > 0.6931471803 to obtain nb³ < 2¹¹³.

An alternative route in Score needs only a single spectral estimate at log n ≥ 27.4. For smaller n, b³ ≤ n suffices. Write m for the exponent of p and G(m) = (4√(m²−1)−2m)/√3. Assign G(m) to p>3, G(2(m−1))/2 to 3 when active, and 2(m−1)/√3 to 2. Include a loss of 7/(2√3) at inactive 3. Weight each term by log p. The sum S satisfies the proved lower bound

    0.845 log n + 0.513 log b ≤ S + 0.76 log 2 + 2.021 log 3.

For m ≥ 3 use √(m²−1) ≥ 0.942m and treat m=2 separately. The unproved frame estimate would give S ≤ 0.674 log n + 10.607. Subtracting leaves 0.171 log(nb³), enough for 2¹¹⁴. In particular, proving the whole weighted progression theorem is unnecessary for this route.

## Binary quadratic equation

For fixed b,d the equation is d³c² − b³a² = 1 with ab³ ≤ 2⁵⁷. In each cone write a = xj + yk and F = Aj² + Bjk + Ck², A>0>C, with j,k positive. A jump r≥1 is certified by one of two exact identities.

    rF(j,k) = kj F(1,r) + (rj−k)(Aj−Crk)
    rF(j,k) = jk F(r,1) + (rk−j)(Ck−Arj)

If F(1,r)>0 and F(j,k)=1 then either k>rj or (j,k)=(1,r). Indeed Aj−Crk ≥ 2, and kj F(1,r) ≥ k. Check that endpoint when inside the bound, then substitute k=rj+l. If F(r,1)<0 then j>rk, so substitute j=rk+l. Both changes are unimodular. If F(1,1)=0 the factorization (j−k)(Aj−Ck) excludes one. If x+y exceeds the cap there is no interior point to check. This proves the validity of arbitrary accepted jump lists, even if they were generated incorrectly or maliciously.

## A division-free route to two lattice vectors

Let h=ab, w=cd, ω²=−b and α=1+hω. Then α times its conjugate equals c²d³ = dw² and w³ = c times this norm. For z=uα+wK with K=vω the normalized norm N(z)/w has Gram matrix

    [ cd²    bh ]
    [ bh     bw ]

with determinant b. Gauss reduction is implemented by nearest-integer shears and swaps decreasing the positive first coefficient. This produces a unimodular basis z,y with coefficients A,X,C satisfying AC−X²=b, |2X|≤A≤C. Hence 3A²≤4b and A≤836. For g=z conjugate(y)/w, the real part is X and the other coefficient is ±1.

The divisions in the following formulas are shorthand for proved integer identities. Put t=z³/α and s=α conjugate(z)²/w². Expand the first cube and use w³=cα conjugate(α) on the constant term. In the second expansion use α conjugate(α)=dw² on the two terms containing conjugate(α). All remaining factors are integral. Then

    ts=A²z,   t²s³=A⁶α,   N(t)=A³c,   N(s)=A²d.

The same expansion with mixed factors proves divisibility by Aⁱ of t conjugate(g)ⁱ for i≤3 and s gⁱ for i≤2. These are necessary lattice tests. No class number one assumption enters. This obtains search constraints without a principality proof for the two factors.

The remaining challenge is a tractable, certified enumeration for every allowed reduced form and short vector. The fixed-kernel quadratic verifier cannot by itself handle the entire product bound bd ≤ 2³⁸. The paper instead lists primitive short vectors in two lattices and uses both quadratic and cubic cone tests for the partner.

## Certified ideal powers and long vectors

Write J = (A,g) and J′ = (A,conjugate(g)). The products of generators prove JJ′ ⊆ (A). Conversely, primitivity gives Ai + 2Xj + Ck = 1. For a vector u satisfying the layer congruences, set v = u conjugate(g)/A. Induction puts u,v in the preceding power, and u = A(iu+jv)+g(ju+kv) gives membership in the next power. In particular t belongs to J³ and s belongs to J′². The product of any two vectors from the first power lattice and three from the second is divisible by A⁶. If one of t,s were an integer multiple of another lattice vector, taking the real part in t²s³ would force this multiplier to divide 1.

For u,v in Jᵉ the imaginary component of v conjugate(u) is their determinant and is divisible by Aᵉ. Thus if a proposed pair has determinant ±Aᵉ then Cramer's rule represents every element of this ideal power with integral coordinates. The same holds upon exchanging J,J′. Up to overall sign choose coordinates (m,n) with n>0 or n=0 and m>0. If n<m take (m−n,n) in the cone (u,u+v). Otherwise if m>0 take (m,n−m) in (u+v,v). If m≤0 take (n,−m) in (v,−u). Each first coordinate is positive and the second is nonnegative. A common divisor of the coordinates divides 1 by primitivity. This gives a half-open partition and includes all three initial rays.

For a fixed short vector, the normalized real part for the other vector is a homogeneous binary form of degree two or three. Multilinear divisibility justifies dividing the mixed coefficients by A⁶. The norm is a quadratic form with natural coefficients after checking all three Gram entries. In an open sector, nonnegative coefficients and value at (1,1) at least two exclude both signs of the required value. The same holds after negation. The norm value at (1,1) is a lower bound. Otherwise test the diagonal, where homogeneity forces the coordinates to be one, and split by the smaller coordinate. This procedure proves a universal property of every accepted norm without trusting any estimate of the recursion depth.

## Local estimates and the archimedean error

Write r²=3, ζ²−rζ+1=0, I²=−1 and z¹²−1=2Inz⁶. At an active place one of the twelve roots t=ζⁱ satisfies |6| |z−t| ≤ |n|. The centered triple makes n/36 integral locally at each active place. At 2 this uses 4∣n, and at an active 3 it uses 9∣n. With u=n/36 substitute z=t+6uX and divide the equation by 72u. The resulting integral equation has a unit derivative at the selected root, even at the wild primes. The jet product and sum error bounds then give control of the derivative of the ratio of the transformed row entries. At inactive places the identity z²⁴−1=4n(n+Iz⁶)z¹² supplies the separate analysis of 3.

The finite absolute values used here already contain the local degree. For places above p the sum of −log|p| divided by the field degree is log p. Applying this to each local gain gives exactly Score.total. Similarly, at any finite place the maximum norm of the pair a(z+1), a(ζz+r−ζ) equals |a|. The finite sum of its negative log norms divided by the field degree is the mean archimedean log length in split coordinates minus splitHeight.

At one base embedding let s consist of the k distinct split ratios. Its elements are roots of the degree-twelve equation above. The function off(z)=z/(1+|z|²) is odd. Its sum on the entire set of roots vanishes, so its sum on s has norm bounded by (12−k)exp(−2h). After multiplication by 2/k this improves the direct error bound 2exp(−2h) for large k. For k≥9 use (12−k)/12 ≤ log(12/k) and log n exp(−2h) ≤ 27.4/90. For k≤8 the old estimate at 8 suffices. In both cases the error costs at most the saving from log(12/k). Taking 12 as the witness in Score.Comparison now works for any actual degree between 2 and 12.

## Balancing in the field of the point

For q=(ζz+r−ζ)/(z+1), put U=q²−rq+1. A direct expansion gives U=z/(z+1)². The identity (z⁶−In)²=1−n² proves integrality of z. Inversion switches I to −I, so z⁻¹ is integral as well. Consequently U⁻¹=z+z⁻¹+2 is integral, including in the smaller field containing r and q. At each finite place this forces |U|≥1. The triangle inequality gives equality for |q|≤1, and for |q|>1 the leading term dominates. Thus |U|=max(1,|q|)² at all finite places, with no change of local degree.

For the integral row (a,aq) the local negative log norm is −log|a|−log|U|/2. At infinity the associated split log length is log|a|+log|U|/2+splitHeight. Applying the product formula twice gives the finite sum exactly. To balance the rows, prescribe −log|U|/2−splitHeight at all infinite places to within an arbitrary positive tolerance. At each place the required open interval of norms contains a positive rational, and weak approximation provides a common field element. A single nonzero integer clears both denominators. A further positive integer factor makes the logarithmic shift arbitrarily large. The same shift applies to every embedding. This gives the representatives needed along an unbounded collection of scales.

## From the balanced rows to scalar bounds

For the ith flag (x,y) the norm form x²−rxy+y² equals (2+r)ⁱ by induction under the explicit turn. This has finite norm one since 2−r is the inverse of 2+r. At infinity the squared length of the transformed flag is 2|2+r|ⁱ. Its mean log length is therefore log(2)/2 by the product formula.

Write D = 4 log(8)/[E:ℚ] and M = 2L−D+log(k/2). Split log lengths within ε of L give weights exp(2l−D) in the graph. The initial matrix is the sum of two outer products of total trace four. Each projector has trace one. When 2L > log(2/ε)+D, the initial trace contribution can be absorbed to give trace/2 ≤ exp(M+3ε). The determinant is bounded above by the square of half the trace. The energy is bounded below by exp(M−2ε−2b) times the Euclidean squared norm, where b is the off-diagonal allowance. Here exp(−2b)≤1−b for 0≤b≤1/2. Cauchy applied to the solution of the matrix equation gives the dual norm bound. Thus the volume cost is at most M+3ε and each fee is at most the flag log length plus b+3ε. The approximation gives a lower bound L−ε−splitHeight on the sum of the normalized finite losses. Substitution in the relative inequality cancels L and D, leaving at most (5R+6W)ε in addition to the off-diagonal term, with W the sum of the active weights. Taking ε arbitrarily small is justified algebraically in RowLimit.

## Closing the analytic estimate

The proofs in relative/ implement the spectral estimate directly for the quadratic base. They apply the absolute window-price construction over the point field E. The relative slots in the flagged measurements are the embeddings over F = ℚ(√3). A prime p away from 2 and 3 acts on F according to its class modulo 12. For each of the two actions the weighted prime and Mertens sums have half the unrestricted density. The proofs use the twist by the quadratic character, including the zero-free region, contour shift, desmoothing and summation by parts. This gives a supply for each required restriction, even though the bases for different restrictions may occur on different high bands.

Write k = [E:F], e = 2k, B = log 8, R = 7/√3. The uniform construction uses the metric I + T* T. The finite-place charges include the relative discriminant correction. Multiplying by k and using e = 2k cancels the two root-discriminant terms. The base contributes log 12. The shift introduced to match the point-field row estimate cancels before the limit. The result bounds the local score sum by

    R (2 h_sp + log(k/2) + log 8 + log 12 + 4 θ) + 2 ε W.

Here W is the total weight, and ε comes from the missing directions in the frame. For 2 ≤ k ≤ 12, the saving R log(12/k) pays the entire term 2 ε W. [Height364](relative/Height364.lean) gives the stated bound on nb³. Its last corollary takes the sole remaining input FineCensus 32736.

There is a gain from keeping the constant in the calibration. For this band the two constants satisfy

    θ_spectral + (1 − γ)/14 = θ_score.

The original upper estimate θ_score ≤ −0.962 and the bounds on log 2, log 7 and log(2π) give θ_spectral ≤ −0.9922 after eliminating γ. [SharpBridge](relative/SharpBridge.lean) retains this value through the row limit. The weighted estimate in [SharpHeight](relative/SharpHeight.lean) then gives

    0.34258 log a + 1.04577 log b ≤ 10.12 + fee₂ log 2 + fee₃ log 3.

It applies whenever log n ≥ 27.4. The complementary range is handled directly in [Sieve14Tight](JSP300/Sieve14Tight.lean).

## Recovering the successor kernel

Let n = a²b³ and n + 1 = c²d³. For fixed b split the search at d = T. If d > T and n + 1 ≤ H then c²(T+1)³ ≤ H. Choose r = cd modulo b. Then c ≡ r³ modulo b. With s = cd taken modulo b³, the identities s²d = 1, s³ = c and (s − r)³ = 0 hold. Expand to second order to obtain

    9 r⁸ d ≡ 20 r⁶ + 5 c² − 16 r³ c   (mod b³).

The proof in [CubicLift](JSP300/CubicLift.lean) is a polynomial identity over a commutative ring. It does not require that b be prime or that cubing on the units be injective. For any g > 0 and m satisfying gm = b³, it suffices to supply u with u 9 r⁸ ≡ g modulo b³. Multiply the right hand side by u, take the least nonnegative residue modulo b³ and divide by g. This gives exactly d modulo m. Typically g = 1, or g = 9 when 3 divides b. The right hand side is nonnegative since it equals 4(c−2r³)² + c² + 4r⁶.

Every admissible r is a unit modulo b. [CubicTail](JSP300/CubicTail.lean) checks the inverse witness for each unit, visits c in its progression with step b, and considers the progression of d with step m. A row can stop as soon as c²d³ exceeds H. Running out of steps before reaching that bound fails the check. The congruences c odd and d ≡ 1 modulo 4 follow from 4 dividing n. For each remaining d the quotient (c²d³−1)/b³ would have to be a square. [CubicBridge](JSP300/CubicBridge.lean) checks both ends of the interval of r. [Partition](JSP300/Partition.lean) joins this tail to a separate head proof.

## Cubic approximation on an ideal lattice

After fixing a short t and one of the half-open cones for s, the norm of
s is a quadratic form q(j,k) with nonnegative coefficients. Primitive
coordinates are coprime. The normalized real part is a cubic f(j,k) and a
solution requires |f| = 1. The axis k = 0 forces j = 1, and this ray is
checked against the tail threshold. On j,k > 0 the inequality
2jk ≤ j² + k² gives
q(j,k) ≤ (max(q.a,q.c)+q.b)(j²+k²). This supplies the lower bound in
the determinant test. The opposite bound on q gives coordinatewise
upper bounds. When the determinant vanishes, primitive coordinates
force equality with the reduced fraction supplied in the certificate,
which must itself fail the unit test.

A split replaces the two positive coordinates by (j-k,k) or (j,k-j).
The diagonal is checked separately. At a general reduced form the
coefficient divisions use integrality from the multilinear ideal
identity. For b = 2,3 the reduced primitive form has leading coefficient
one, and both signs of the real coordinate suffice after conjugation.
