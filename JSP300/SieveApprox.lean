import JSP300.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Erdos364.Sieve.Approx

/-- A proposed fraction r/s excluding an entire Pell equation below height H.
All checks take place in the natural numbers, including the absolute residual. -/
def reject (K L H r s : ℕ) : Bool :=
  let x := L*s^2
  let y := K*r^2
  let e := (x-y)+(y-x)
  r.gcd s == 1 && x != y+1 && H*e^2 < L*(K*r-s^2)^2

private lemma gap {x y : ℕ} (h : x < y) : x^2+y ≤ y^2 := by
  have hh := Nat.mul_le_mul_right y (show x+1 ≤ y from h)
  have hu := Nat.mul_le_mul_left x h.le
  rw [Nat.add_mul,one_mul] at hh
  simpa only [sq] using (Nat.add_le_add_right hu y).trans hh

/-- The determinant vanishes even without assuming the candidate coprime.
The lemma accepts either sign of the approximation residual and permits c=1. -/
theorem determinant {K L H r s a c : ℕ} (hc : 0 < c)
    (he : L*c^2=K*a^2+1) (hb : L*c^2 ≤ H)
    (ht : H*((L*s^2-K*r^2)+(K*r^2-L*s^2))^2 < L*(K*r-s^2)^2) :
    a*s=r*c := by
  let e := (L*s^2-K*r^2)+(K*r^2-L*s^2)
  have hsq : L*(e*c)^2 < L*(K*r-s^2)^2 := by
    calc
      _ = L*c^2*e^2 := by ring
      _ ≤ H*e^2 := Nat.mul_le_mul_right _ hb
      _ < _ := ht
  have hlt : e*c < K*r-s^2 := by
    by_contra! hbad
    exact hsq.not_ge (Nat.mul_le_mul_left L (Nat.pow_le_pow_left hbad 2))
  have hlim : e*c^2+s^2 < K*(r*c) := by
    have hmul := Nat.mul_lt_mul_of_pos_right (show e*c+s^2 < K*r by omega) hc
    rw [Nat.add_mul,mul_assoc,← sq,mul_assoc] at hmul
    exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hc) _) hmul
  have hid : K*(a*s)^2+s^2 = L*s^2*c^2 := by
    calc
      _ = (K*a^2+1)*s^2 := by ring
      _ = _ := by rw [← he]; ring
  have hnear : K*(r*c)^2 = K*r^2*c^2 := by ring
  have h1 := Nat.mul_le_mul_right (c^2) (show L*s^2 ≤ K*r^2+e by unfold e; omega)
  have h2 := Nat.mul_le_mul_right (c^2) (show K*r^2 ≤ L*s^2+e by unfold e; omega)
  rw [Nat.add_mul] at h1 h2
  rcases lt_trichotomy (a*s) (r*c) with h|h|h
  · have hh := Nat.mul_le_mul_left K (gap h)
    rw [Nat.mul_add] at hh
    omega
  · exact h
  · have hh := Nat.mul_le_mul_left K (gap h)
    have hle := Nat.mul_le_mul_left K h.le
    rw [Nat.mul_add] at hh
    omega

theorem sound {K L H r s a c : ℕ} (ha : 0 < a) (hc : 0 < c)
    (he : L*c^2=K*a^2+1) (hb : L*c^2 ≤ H) (ok : reject K L H r s=true) :
    False := by
  simp only [reject,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at ok
  have hdet := determinant hc he hb ok.2
  have hc' : c ∣ K*a^2+1 := by
    rw [← he]
    exact dvd_mul_of_dvd_right (dvd_pow_self c (by decide : 2 ≠ 0)) _
  have ha' : a ∣ K*a^2 := dvd_mul_of_dvd_right (dvd_pow_self a (by decide : 2 ≠ 0)) _
  have hcop := ((consecutive_coprime (K*a^2)).of_dvd_left ha').of_dvd_right hc'
  have hrs : r.Coprime s := ok.1.1
  have hr : r ∣ a := hrs.dvd_of_dvd_mul_right (by rw [hdet]; exact dvd_mul_right _ _)
  have hl : a ∣ r := hcop.dvd_of_dvd_mul_right (by rw [← hdet]; exact dvd_mul_right _ _)
  have har := Nat.dvd_antisymm hl hr
  subst r
  have hsc := Nat.eq_of_mul_eq_mul_left ha hdet
  subst s
  exact ok.1.2 he

end Erdos364.Sieve.Approx
