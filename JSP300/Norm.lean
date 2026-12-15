import Mathlib.Tactic.LinearCombination
import JSP300.Gauss
import Mathlib.NumberTheory.Zsqrtd.Basic

namespace Erdos364.Lattice
open Zsqrtd

private lemma norm_pow {D : ℤ} (z : ℤ√D) (k : ℕ) : (z^k).norm = z.norm^k :=
  map_pow Zsqrtd.normMonoidHom z k

lemma cancelScalar {D w : ℤ} (hw : 0 < w) {x y : ℤ√D}
    (he : (w : ℤ√D)^2*x = (w : ℤ√D)^2*y) : x = y := by
  have h2 : w^2 ≠ 0 := by positivity
  rw [← Int.cast_pow] at he
  have hr := congrArg Zsqrtd.re he
  have hi := congrArg Zsqrtd.im he
  simp only [Zsqrtd.intCast_val, re_mul, im_mul, mul_zero, zero_mul, add_zero] at hr hi
  exact Zsqrtd.ext (mul_left_cancel₀ h2 hr) (mul_left_cancel₀ h2 hi)

/-- A division-free version of z³/α and α*conj(z)²/w². The hypotheses
are precisely w = c*d and N(α) = c²*d³. No principality assumption. -/
theorem integral_vectors {D c d u : ℤ} (α K : ℤ√D)
    (hα : α.norm = c^2*d^3) :
    let w := (↑(c*d) : ℤ√D)
    let z := u*α+w*K
    ∃ t s : ℤ√D, α*t = z^3 ∧ w^2*s = α*(star z)^2 := by
  intro w z
  have h : α*star α = (c : ℤ√D)^2*d^3 := by
    rw [← norm_eq_mul_conj, hα]; push_cast; rfl
  refine ⟨(u : ℤ√D)^3*α^2 + 3*u^2*α*w*K + 3*u*(w*K)^2 + c*K^3*star α,
    (u : ℤ√D)^2*d*star α + 2*u*w*d*star K + α*(star K)^2, ?_, ?_⟩
  · unfold z w
    push_cast
    linear_combination (c:ℤ√D)*K^3*h
  · unfold z w
    rw [star_add, star_mul, star_mul, star_intCast, star_intCast]
    push_cast
    linear_combination -((u:ℤ√D)^2*star α + 2*u*c*d*star K)*h

theorem vector_equation {D a w : ℤ} {α z t s : ℤ√D}
    (hw : 0 < w) (hz : z.norm = a*w)
    (ht : α*t = z^3) (hs : (w:ℤ√D)^2*s = α*(star z)^2) :
    t^2*s^3 = (a:ℤ√D)^6*α := by
  have h : z * star z = (a:ℤ√D)*w := by rw [← norm_eq_mul_conj,hz,Int.cast_mul]
  have hp : t*s = (a:ℤ√D)^2*z := by
    apply cancelScalar hw
    calc
      _ = t*((w:ℤ√D)^2*s) := by ring
      _ = (α*t)*(star z)^2 := by rw [hs]; ring
      _ = z*(z*star z)^2 := by rw [ht]; ring
      _ = _ := by rw [h]; ring
  apply cancelScalar hw
  calc
    _ = (t*s)^2*((w:ℤ√D)^2*s) := by ring
    _ = (a:ℤ√D)^4*α*(z*star z)^2 := by rw [hp,hs]; ring
    _ = _ := by rw [h]; ring

theorem vector_norms {D a c d : ℤ} {α z t s : ℤ√D}
    (hc : 0 < c) (hd : 0 < d) (hα : α.norm = c^2*d^3)
    (hz : z.norm = a*(c*d))
    (ht : α*t = z^3) (hs : (↑(c*d):ℤ√D)^2*s = α*(star z)^2) :
    t.norm = a^3*c ∧ s.norm = a^2*d := by
  have ht' := congrArg Zsqrtd.norm ht
  have hs' := congrArg Zsqrtd.norm hs
  rw [norm_mul, norm_pow,hα,hz] at ht'
  rw [norm_mul, norm_pow,norm_intCast,norm_mul,norm_pow,norm_conj,hα,hz] at hs'
  constructor
  · apply mul_left_cancel₀ (show c^2*d^3 ≠ 0 by positivity)
    rw [ht']; ring
  · apply mul_left_cancel₀ (show (c*d*(c*d))^2 ≠ 0 by positivity)
    rw [hs']; ring

end Erdos364.Lattice
