import JSP300.SieveFilter
import JSP300.Lucas

namespace Erdos364.Sieve.Lower

/-- Exclusive upper bound for a * b³. The first argument is periodic modulo 36. -/
def bound (a b : ℕ) : ℕ :=
  if a%2 ≠ 0 ∧ b%2 ≠ 0 then 0
  else if a*b%3 = 0 then
    if a%2=1 then 366028679279376
    else if a%4=2 ∧ b%2=1 then 237494511599616 else 108452942008704
  else if a%9=1 ∨ a%9=8 then
    if a%2=1 then 12824703626379264
    else if a%4=2 ∧ b%2=1 then 8226356490141696 else 3799912185593856
  else 0

/-- All primes through 127. Soundness only uses that the gcd divides b. -/
def testProduct := 4014476939333036189094441199026045136645885247730

/-- The unique failed rough test, for a = 20015 and b = 8390. -/
def residual := 236590374314086775000

def row (b : ℕ) : Bool :=
  let g := b.gcd testProduct
  g.gcd (b/g) != 1 ||
    (List.range 36).all fun j =>
      let x := j+2
      let m := (bound x b + b^3 - 1) / b^3
      (List.range ((m+35-x)/36)).all fun k =>
        let n := (x+36*k)^2 * b^3
        filtered n || n == residual

def grid (i : ℕ) : Bool :=
  (List.range 4).all fun j => row (8192+4*i+j)

def Grids : Prop := ∀ i, i < 2048 → grid i = true

set_option maxRecDepth 4096

private theorem last_prime : Nat.Prime 148395509764387 := by
  have h1 : Nat.Prime 53222921 :=
    Lucas.certify 53222921 3 26 [2,2,2,5,17,23,41,83]
      ⟨by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, True.intro⟩ (by decide +kernel)
  have h2 : Nat.Prime 1383795947 :=
    Lucas.certify 1383795947 5 31 [2,13,53222921]
      ⟨by decide, by decide, h1, True.intro⟩ (by decide +kernel)
  exact Lucas.certify 148395509764387 2 48 [2,3,61,293,1383795947]
    ⟨by decide, by decide, by decide, by decide, h2, True.intro⟩ (by decide +kernel)

theorem residual_out : ¬ Triple residual := by
  intro h
  exact obstruction last_prime (by decide +kernel : 148395509764387 ∣ residual+1)
    (by decide +kernel) h.right

end Erdos364.Sieve.Lower
