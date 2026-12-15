import JSP300.Short
import JSP300.SieveCubicApprox

namespace Erdos364.Fraction
open Long Sieve.CubicApprox

/-- A lower bound on the Euclidean norm in the coordinates of this cone. -/
def lower (q : Norm) (T : ℕ) := T / (max q.a q.c + q.b) + 1

lemma lower_le {q : Norm} {T j k : ℕ} (ha : 0 < q.a) (h : T < q.eval j k) :
    lower q T ≤ j^2+k^2 := by
  have hm : 0 < max q.a q.c := ha.trans_le (le_max_left _ _)
  rw [lower, Nat.succ_le_iff, Nat.div_lt_iff_lt_mul (by positivity)]
  apply h.trans_le
  unfold Norm.eval
  have he : 2*j*k ≤ j^2+k^2 := by nlinarith [sq_nonneg ((j:ℤ)-k)]
  linarith only [Nat.mul_le_mul_left q.b he,
    Nat.mul_le_mul_right (j^2) (le_max_left q.a q.c),
    Nat.mul_le_mul_right (k^2) (le_max_right q.a q.c)]

def direct (A B C D : ℤ) (X Y N r s : ℕ) : Bool :=
  if A > 0 then gate A B C (-D) X Y N r s
  else gate (-A) (-B) (-C) D X Y N r s

private theorem reject {A B C D : ℤ} {X Y N r s j k : ℕ}
    (hj : 0 < j) (hk : 0 < k) (hx : j ≤ X) (hy : k ≤ Y)
    (hn : N ≤ j^2+k^2) (hp : j.Coprime k) (hr : r.Coprime s)
    (hf : ((Form.cube A B C D).eval j k).natAbs = 1)
    (ok : direct A B C D X Y N r s = true) : False := by
  have hv : |(Form.cube A B C D).eval j k| = 1 := by rw [← Int.natCast_natAbs,hf]; rfl
  have hx' : (j:ℤ) ≤ X := by exact_mod_cast hx
  have hy' : (k:ℤ) ≤ Y := by exact_mod_cast hy
  have hn' : (N:ℤ) ≤ (j:ℤ)^2 + (k:ℤ)^2 := by exact_mod_cast hn
  unfold direct at ok
  split at ok
  · apply sound hj hk hx' hy' hn' hp hr _ ok
    rw [← hv]
    congr 1
    unfold form Form.eval
    ring
  · apply sound hj hk hx' hy' hn' hp hr _ ok
    rw [← hv, ← abs_neg ((Form.cube A B C D).eval j k)]
    congr 1
    unfold form Form.eval
    ring

def test (T M : ℕ) (q : Norm) (f : Form) (rev r s : ℕ) : Bool :=
  match f with
  | .quad .. => false
  | .cube a b c d =>
    let X := (M/q.a).sqrt
    let Y := (M/q.c).sqrt
    decide (0 < q.a ∧ 0 < q.c) && (r.gcd s == 1) &&
      if rev == 0 then direct a b c d X Y (lower q T) r s
      else direct d c b a Y X (lower q T) r s

theorem test_sound {T M rev r s j k : ℕ} {q : Norm} {f : Form}
    (hj : 0 < j) (hk : 0 < k) (hp : j.Coprime k)
    (hl : T < q.eval j k) (hu : q.eval j k ≤ M) (hf : (f.eval j k).natAbs = 1)
    (ok : test T M q f rev r s = true) : False := by
  cases f with
  | quad => simp [test] at ok
  | cube a b c d =>
    simp only [test, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
    obtain ⟨⟨⟨ha,hc⟩,hr⟩,ok⟩ := ok
    obtain ⟨hx,hy⟩ := coords_le ha hc hu
    have hn := lower_le ha hl
    split at ok
    · exact reject hj hk hx hy hn hp hr hf ok
    · apply reject hk hj hy hx (by rwa [add_comm] at hn) hp.symm hr _ ok
      rw [show (Form.cube d c b a).eval k j = (Form.cube a b c d).eval j k by
        simp only [Form.eval]; ring]
      exact hf

end Erdos364.Fraction
