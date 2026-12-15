import Mathlib.Tactic.Ring
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! A direct congruence for the long successor kernel. Write r = cd mod b.
Then c is r³ modulo b, and d is recovered modulo b³ up to a factor of 9.
The certificate needs one inverse per class r, independent of the value of c. -/
namespace Erdos364.Lift

private theorem taylor {R : Type*} [CommRing R] (r s d : R) (hs : s^2*d = 1)
    (hn : (s-r)^3 = 0) :
    9*r^8*d = 20*r^6 + 5*(s^3)^2 - 16*r^3*s^3 := by
  linear_combination
    (9*(3*r^4*s^2 - 8*r^5*s + 6*r^6))*hs -
    (9*r^4*(3*s+r)*d + 5*s^3 + 15*r*s^2 + 30*r^2*s + 34*r^3)*hn

def poly (r c : ℕ) := 20*r^6 + 5*c^2 - 16*r^3*c

private theorem poly_cast (m r c : ℕ) :
    (poly r c : ZMod m) = 20*(r:ZMod m)^6 + 5*(c:ZMod m)^2 - 16*(r:ZMod m)^3*c := by
  have h : 16*r^3*c ≤ 20*r^6 + 5*c^2 := by
    have hs : 0 ≤ ((c:ℤ)-2*r^3)^2 := sq_nonneg _
    have hh : (16:ℤ)*r^3*c ≤ 20*(r:ℤ)^6 + 5*(c:ℤ)^2 := by
      nlinarith only [hs,sq_nonneg (c:ℤ),sq_nonneg ((r:ℤ)^3)]
    exact_mod_cast hh
  rw [poly,Nat.cast_sub h]
  push_cast
  ring

theorem cubic {b a c d : ℕ} (he : c^2*d^3 = a^2*b^3+1) :
    let r := c*d % b
    c % b = r^3 % b ∧ (9*r^8*d) % b^3 = poly r c % b^3 := by
  intro r
  constructor
  · apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
    have h := congrArg (fun n : ℕ => (n : ZMod b)) he
    push_cast at h
    rw [ZMod.natCast_self] at h
    simp only [zero_pow (by decide : 3 ≠ 0),mul_zero,zero_add] at h
    rw [Nat.cast_pow,show (r : ZMod b) = c*d by rw [show r = c*d%b from rfl,ZMod.natCast_mod,Nat.cast_mul]]
    linear_combination -(c:ZMod b)*h
  · apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
    let s : ZMod (b^3) := (c:ZMod (b^3))*d
    have h := congrArg (fun n : ℕ => (n : ZMod (b^3))) he
    rw [Nat.cast_add,Nat.cast_mul (a^2),ZMod.natCast_self,mul_zero,zero_add] at h
    push_cast at h
    have hs : s^2*d = 1 := by unfold s; linear_combination h
    have hc : s^3 = c := by unfold s; linear_combination (c:ZMod (b^3))*h
    have hr : s-r = (b:ZMod (b^3)) * ↑(c*d/b) := by
      have hq := congrArg (fun n : ℕ => (n : ZMod (b^3))) (Nat.mod_add_div (c*d) b)
      rw [Nat.cast_add,Nat.cast_mul b,Nat.cast_mul c] at hq
      exact sub_eq_iff_eq_add.mpr ((add_comm _ _).trans hq).symm
    have hn : (s-r)^3 = 0 := by
      rw [hr,mul_pow,← Nat.cast_pow,ZMod.natCast_self,zero_mul]
    have ht := taylor (r:ZMod (b^3)) s d hs hn
    rw [hc] at ht
    rw [poly_cast]
    push_cast
    exact ht

def candidate (b g u r c : ℕ) := (u*poly r c % b^3)/g

theorem candidate_eq {b a c d g u r m : ℕ}
    (he : c^2*d^3 = a^2*b^3+1) (hr : r = c*d%b)
    (hu : u*(9*r^8) % b^3 = g % b^3) (hg : 0 < g) (hm : b^3 = g*m) :
    candidate b g u r c = d%m := by
  have h : 9*r^8*d ≡ poly r c [MOD b^3] := hr.symm ▸ (cubic he).2
  have h1 : u*(9*r^8) ≡ g [MOD b^3] := hu
  have h2 := (h.mul_left u).symm
  rw [← mul_assoc] at h2
  have h3 : u*poly r c % b^3 = g*d % b^3 := h2.trans (h1.mul_right d)
  rw [candidate,h3,hm,Nat.mul_mod_mul_left,Nat.mul_div_cancel_left _ hg]

end Erdos364.Lift
