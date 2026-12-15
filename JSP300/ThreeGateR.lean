import JSP300.ThreeGate
import Mathlib.Tactic.LinearCombination

namespace Erdos364.Three
open Zsqrtd

abbrev R := Zsqrtd (-3)

private lemma square3 : ∀ x y : Z, ((x^2 + 3*y^2 = 1 ∨ x^2 + 3*y^2 = 8) ∧
    (x^2 - 3*y^2 = 1 ∨ x^2 - 3*y^2 = 8)) →
    (x=1 ∨ x=8) ∧ (y=0 ∨ y=3 ∨ y=6) := by decide +kernel

private lemma unit3 : ∀ x y : Z, x*y^3=1 ∨ x*y^3= -1 → x=1 ∨ x=8 := by
  decide +kernel

private lemma norm3 : ∀ x y : Z, x^2*y^3=1 → x=1 ∨ x=8 := by
  decide +kernel

lemma real_mod (t s : R) :
    ((t^2*s^3).re : Z) = ((t.re:Z)^2-3*(t.im:Z)^2)*(s.re:Z)^3 := by
  simp only [pow_succ,pow_zero,one_mul,re_mul,im_mul]
  push_cast
  have h9 : (9:Z) = 0 := by decide
  linear_combination (-((t.re:Z)^2-3*(t.im:Z)^2)*s.re*(s.im:Z)^2 -
    2*(t.re:Z)*(t.im:Z)*((s.re:Z)^2*s.im-(s.im:Z)^3))*h9

def gate3 (D c : ℕ) (t : R) : Bool :=
  decide (c^2*D^3 ≤ 2^92) && (t.re%9 == 1 || t.re%9 == 8) && t.im%3 == 0

variable {n a c d D : ℕ} {t s : R}

theorem gate3_sound (hb : Budget) (h : Triple n) (f : Rep n a 3)
    (ht : t.norm = c) (hr : |(t^2*s^3).re| = 1) (he : c^2*d^3 = n+1) (hle : D ≤ d) :
    gate3 D c t = true := by
  have hn := height_three hb h f
  have hh : c^2*D^3 ≤ 2^92 := by
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle 3)).trans
    rw [he]
    exact (show n+1 ≤ 2^(bits3 a) from hn).trans (by unfold bits3; split <;> decide)
  have h9 : 9 ∣ n := by
    rw [f.eq]; exact dvd_mul_of_dvd_right (by decide : 9 ∣ 3^3) _
  have hc : (c:Z)^2*d^3 = 1 := by
    rw [← Nat.cast_pow,← Nat.cast_pow,← Nat.cast_mul,he,Nat.cast_add,
      (ZMod.natCast_eq_zero_iff _ _).mpr h9,Nat.cast_one,zero_add]
  have ht' : (t.re:Z)^2+3*(t.im:Z)^2 = (c:Z) := by
    rw [← Int.cast_natCast,← ht,norm_def]
    push_cast
    ring
  have hu := norm3 _ _ hc
  rw [← ht'] at hu
  have hv : ((t.re:Z)^2-3*(t.im:Z)^2)*(s.re:Z)^3 = 1 ∨ ((t.re:Z)^2-3*(t.im:Z)^2)*(s.re:Z)^3 = -1 := by
    rw [← real_mod]
    rcases (abs_eq (by decide : (0:ℤ) ≤ 1)).mp hr with hr|hr <;> simp [hr]
  obtain ⟨hx,hy⟩ := square3 _ _ ⟨hu,unit3 _ _ hv⟩
  simp only [gate3,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
  refine ⟨⟨hh,?_⟩,?_⟩
  · have hval := ZMod.val_intCast (n:=9) t.re
    rw [show (9:ℤ) = ↑(9:ℕ) by rfl,← hval]
    rcases hx with hx|hx <;> rw [hx] <;> decide
  · have hval := ZMod.val_intCast (n:=9) t.im
    have hmod : t.im%9=0 ∨ t.im%9=3 ∨ t.im%9=6 := by
      rw [show (9:ℤ) = ↑(9:ℕ) by rfl,← hval]
      rcases hy with hy|hy|hy <;> rw [hy] <;> decide
    omega

end Erdos364.Three
