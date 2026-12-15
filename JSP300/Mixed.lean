import JSP300.Norm
import Mathlib.Tactic.IntervalCases

namespace Erdos364.Lattice
open Zsqrtd

/-- A congruence description using the conjugate generators of an ideal power. -/
def Layer {D : ℤ} (a : ℤ) (g u : Zsqrtd D) (e : ℕ) : Prop :=
  ∀ i : ℕ, i ≤ e → (a : Zsqrtd D)^i ∣ u * g^i

variable {D : ℤ}

private lemma clear {c d : ℤ} {α : Zsqrtd D} (hc : 0 < c) (hd : 0 < d)
    (hα : α.norm = c^2*d^3) {x y : Zsqrtd D} (e : α*x = α*y) : x = y := by
  have e' := congrArg (fun z => star α * z) e
  rw [← mul_assoc, ← mul_assoc, mul_comm (star α), ← norm_eq_mul_conj,hα] at e'
  have h : c^2*d^3 ≠ 0 := by positivity
  have hr := congrArg Zsqrtd.re e'
  have hi := congrArg Zsqrtd.im e'
  simp only [Zsqrtd.intCast_val, re_mul, im_mul, mul_zero, zero_mul, add_zero] at hr hi
  exact Zsqrtd.ext (mul_left_cancel₀ h hr) (mul_left_cancel₀ h hi)

private lemma mixed3 {α w : Zsqrtd D} (hw : α ∣ w^3)
    (u v r K L M : Zsqrtd D) :
    α ∣ (u*α+w*K)*(v*α+w*L)*(r*α+w*M) := by
  obtain ⟨q,hq⟩ := hw
  refine ⟨u*(v*α+w*L)*(r*α+w*M)+w*K*v*(r*α+w*M)+w^2*K*L*r+q*K*L*M, ?_⟩
  linear_combination K*L*M*hq

private lemma mixed2 {α w : Zsqrtd D} (hw : w^2 ∣ α*star α) (h : star w = w)
    (u v K L : Zsqrtd D) :
    w^2 ∣ α*star (u*α+w*K)*star (v*α+w*L) := by
  obtain ⟨q,hq⟩ := hw
  rw [star_add, star_add, star_mul,star_mul,star_mul,star_mul]
  rw [h]
  refine ⟨q*(star u*(star α*star v+w*star L) + w*star K*star v)+α*star K*star L, ?_⟩
  linear_combination (star u*(star α*star v+w*star L) + w*star K*star v)*hq

theorem layers {c d a : ℤ} {α z y g t s : Zsqrtd D}
    (hc : 0 < c) (hd : 0 < d) (hα : α.norm = c^2*d^3)
    (hz : z.norm = a*(c*d))
    (z_in : ∃ u K : Zsqrtd D, z = u*α+↑(c*d)*K)
    (y_in : ∃ v L : Zsqrtd D, y = v*α+↑(c*d)*L)
    (hG : z*star y = (↑(c*d):Zsqrtd D)*g)
    (ht : α*t = z^3) (hs : (↑(c*d):Zsqrtd D)^2*s = α*(star z)^2) :
    Layer a (star g) t 3 ∧ Layer a g s 2 := by
  let w : Zsqrtd D := ↑(c*d)
  have hw : star w = w := star_intCast _
  have e1 : z*star g = (a:Zsqrtd D)*y := by
    apply cancelScalar (show 0 < c*d by positivity)
    have h' := congrArg star hG
    rw [star_mul,star_star,star_mul,star_intCast] at h'
    calc
      _ = w*z*(star g*w) := by unfold w; ring
      _ = w*(z*star z)*y := by rw [← h']; ring
      _ = _ := by rw [← norm_eq_mul_conj,hz]; unfold w; push_cast; ring
  have e2 := congrArg star e1
  rw [star_mul,star_star,star_mul,star_intCast,mul_comm g,mul_comm (star y)] at e2
  have h3 : α ∣ w^3 := by
    refine ⟨star α * c, ?_⟩
    rw [← mul_assoc, ← norm_eq_mul_conj,hα]; unfold w; push_cast; ring
  have h2 : w^2 ∣ α*star α := by
    refine ⟨d, ?_⟩
    rw [← norm_eq_mul_conj,hα]; unfold w; push_cast; ring
  obtain ⟨u,K,zu⟩ := z_in
  obtain ⟨v,L,yv⟩ := y_in
  have mix3 (i : ℕ) (hi : i ≤ 3) : α ∣ z^(3-i)*y^i := by
    rw [zu,yv]
    interval_cases i
    · simpa [w,pow_succ,mul_assoc] using mixed3 h3 u u u K K K
    · simpa [w,pow_succ,mul_assoc] using mixed3 h3 u u v K K L
    · simpa [w,pow_succ,mul_assoc] using mixed3 h3 u v v K L L
    · simpa [w,pow_succ,mul_assoc] using mixed3 h3 v v v L L L
  have mix2 (i : ℕ) (hi : i ≤ 2) : w^2 ∣ α*(star z)^(2-i)*(star y)^i := by
    rw [zu,yv]
    interval_cases i
    · simpa [w,pow_succ,mul_assoc] using mixed2 h2 hw u u K K
    · simpa [w,pow_succ,mul_assoc] using mixed2 h2 hw u v K L
    · simpa [w,pow_succ,mul_assoc] using mixed2 h2 hw v v L L
  constructor
  · intro i hi
    obtain ⟨q,hq⟩ := mix3 i hi
    refine ⟨q, clear hc hd hα ?_⟩
    rw [← mul_assoc,ht,show z^3 = z^(3-i)*z^i by rw [← pow_add,Nat.sub_add_cancel hi]]
    rw [mul_assoc, ← mul_pow, e1,mul_pow]
    linear_combination (a:Zsqrtd D)^i*hq
  · intro i hi
    obtain ⟨q,hq⟩ := mix2 i hi
    refine ⟨q, cancelScalar (show 0 < c*d by positivity) ?_⟩
    rw [← mul_assoc,hs,show (star z)^2 = (star z)^(2-i)*(star z)^i by
      rw [← pow_add,Nat.sub_add_cancel hi],mul_assoc, mul_assoc, ← mul_pow,e2,mul_pow]
    change _ = w^2 * _
    linear_combination (a:Zsqrtd D)^i*hq
end Erdos364.Lattice
