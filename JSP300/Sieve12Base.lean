import JSP300.Sieve13Base
import JSP300.SieveBatchFilter

namespace Erdos364.Sieve.Twelve

def select (a b u v w : ℕ) :=
  if a%2=1 then u else if a%4=2 ∧ b%2=1 then v else w

def near (a b : ℕ) : Prop := a^2*b^3%27=1 ∨ a^2*b^3%27=26

instance (a b : ℕ) : Decidable (near a b) := by unfold near; infer_instance

/-- Exclusive upper bound on a * b³, depending on a modulo 108. -/
def bound (a b : ℕ) : ℕ :=
  if a%2 ≠ 0 ∧ b%2 ≠ 0 then 0
  else if a*b%3 = 0 then
    select a b 356241767399424 228509902503936 105553116266496
  else if a%9=1 ∨ a%9=8 then
    if near a b then select a b 19791209299968 12524124635136 5944066965504
    else select a b 12339534735212544 8115632763568128 3706040377703682
  else 0

def reject (n : ℕ) : Bool :=
  filtered n || Batch.reject (if n%3=1 then n-1 else n+1)

theorem reject_sound {n : ℕ} (h : reject n = true) : ¬ Triple n := by
  intro ht
  simp only [reject,Bool.or_eq_true] at h
  rcases h with h|h
  · exact filtered_sound h ht
  split at h
  · exact Batch.reject_sound _ h ht.left
  · exact Batch.reject_sound _ h ht.right

def row (b : ℕ) : Bool :=
  let g := b.gcd Lower.testProduct
  g.gcd (b/g) != 1 ||
    (List.range 108).all fun j =>
      let x := j+2
      let m := (bound x b + b^3 - 1) / b^3
      (List.range ((m+107-x)/108)).all fun k =>
        reject ((x+108*k)^2 * b^3)

def Grids : Prop := ∀ b, 4096 ≤ b → b < 8192 → row b = true

end Erdos364.Sieve.Twelve
