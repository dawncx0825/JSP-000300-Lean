import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-! Reduction of the principal form of discriminant -8 modulo 9.
The two evaluations at 4 and -4 are ring homomorphisms, since 4² = -2
in Z/9Z. -/
namespace Erdos364.Three

open Zsqrtd

abbrev Z := ZMod 9
abbrev T := Zsqrtd (-2)

def pos : T →+* Z := Zsqrtd.lift ⟨4,by decide⟩
def neg : T →+* Z := Zsqrtd.lift ⟨-4,by decide⟩

lemma split_norm (t : T) : pos t * neg t = t.norm := by
  change ((t.re:Z)+t.im*4)*((t.re:Z)+t.im*(-4)) = _
  rw [norm_def,Int.cast_sub,Int.cast_mul,Int.cast_mul,Int.cast_mul,
    show ((-2:ℤ):Z) = 4*4 by decide]
  ring

lemma split_re (t : T) : pos t + neg t = 2*t.re := by
  change ((t.re:Z)+t.im*4)+((t.re:Z)+t.im*(-4)) = _
  ring

private lemma sum_product : ∀ x y : Z, x*y=0 → (x+y=2 ∨ x+y= -2) →
    x=2 ∨ x= -2 ∨ y=2 ∨ y= -2 := by decide +kernel

private lemma forced : ∀ x y : Z, x^2*y^3=2 ∨ x^2*y^3= -2 →
    x=4 ∨ x= -4 := by decide +kernel

private lemma both : ∀ x y : Z, (x*y=3 ∨ x*y=6) → (x=4 ∨ x= -4 ∨ y=4 ∨ y= -4) →
    ((x=3 ∨ x= -3) ∧ (y=4 ∨ y= -4)) ∨ ((x=4 ∨ x= -4) ∧ (y=3 ∨ y= -3)) := by
  decide +kernel

variable {t s : T} {c d : ℕ}

theorem split_gate (ht : t.norm = c) (hs : s.norm = d)
    (hr : |(t^2*s^3).re| = 1) (h9 : 9 ∣ c^2*d^3) :
    pos t=4 ∨ pos t= -4 ∨ neg t=4 ∨ neg t= -4 := by
  have he : ((c:Z)^2*d^3) = 0 := by
    rw [← Nat.cast_pow,← Nat.cast_pow,← Nat.cast_mul]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr h9
  have hn : pos (t^2*s^3) * neg (t^2*s^3) = 0 := by
    rw [map_mul,map_pow,map_pow,map_mul,map_pow,map_pow,mul_mul_mul_comm,
      ← mul_pow,← mul_pow,split_norm,split_norm,ht,hs,Int.cast_natCast,Int.cast_natCast]
    exact he
  have heu : pos (t^2*s^3) + neg (t^2*s^3) = 2 ∨
      pos (t^2*s^3) + neg (t^2*s^3) = -2 := by
    rw [split_re]
    rcases (abs_eq (by decide : (0:ℤ) ≤ 1)).mp hr with hh|hh <;> simp [hh]
  have h := sum_product _ _ hn heu
  rw [map_mul,map_pow,map_pow,map_mul,map_pow,map_pow] at h
  rcases h with h|h|h|h
  · exact (forced _ _ (.inl h)).imp_right Or.inl
  · exact (forced _ _ (.inr h)).imp_right Or.inl
  · exact .inr (.inr (forced _ _ (.inl h)))
  · exact .inr (.inr (forced _ _ (.inr h)))

theorem split_exact (ht : t.norm = c) (hs : s.norm = d)
    (hr : |(t^2*s^3).re| = 1) (h9 : 9 ∣ c^2*d^3) (h27 : ¬27 ∣ c^2*d^3) :
    ((pos t=3 ∨ pos t= -3) ∧ (neg t=4 ∨ neg t= -4)) ∨
    ((pos t=4 ∨ pos t= -4) ∧ (neg t=3 ∨ neg t= -3)) := by
  have hd : ¬3 ∣ d := fun h => h27 (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h 3) _)
  have hc : 3 ∣ c := by
    have h3 : 3 ∣ c^2*d^3 := dvd_trans (by decide : 3 ∣ 9) h9
    rcases Nat.prime_three.dvd_mul.mp h3 with h|h
    · exact Nat.prime_three.dvd_of_dvd_pow h
    · exact (hd (Nat.prime_three.dvd_of_dvd_pow h)).elim
  have hc' : ¬9 ∣ c := fun h => h27
    (dvd_mul_of_dvd_left (dvd_trans (by decide : 27 ∣ 9^2) (pow_dvd_pow_of_dvd h 2)) _)
  apply both _ _ _ (split_gate ht hs hr h9)
  rw [split_norm,ht,Int.cast_natCast]
  rcases (show c%9 = 3 ∨ c%9 = 6 by omega) with h|h
  · left; rw [← ZMod.natCast_mod c 9,h]; rfl
  · right; rw [← ZMod.natCast_mod c 9,h]; rfl

end Erdos364.Three
