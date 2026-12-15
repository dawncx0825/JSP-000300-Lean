import JSP300.CubicLift
import JSP300.LiftSift
import JSP300.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

namespace Erdos364.Lift

def skip (b c d : ℕ) : Bool :=
  let q := (c^2*d^3-1)/b^3
  d%4 != 1 || (c^2*d^3-1)%b^3 != 0 || !Sift.square q

def walk (b T H c m : ℕ) : ℕ → ℕ → Bool
  | 0, d => H < c^2*d^3
  | f+1, d =>
    H < c^2*d^3 || ((d ≤ T || skip b c d) && walk b T H c m f (d+m))

private theorem skip_false {a b c d : ℕ} (he : c^2*d^3 = a^2*b^3+1)
    (hb : 0 < b) (hd : d%4=1) : skip b c d = false := by
  simp [skip,he,hd,Nat.mul_mod_left,Nat.mul_div_cancel _ (pow_pos hb 3),Sift.hit]

theorem walk_false {a b c d T H m f : ℕ}
    (he : c^2*d^3 = a^2*b^3+1) (hb : 0 < b) (hd : d%4=1)
    (ht : T < d) (hh : c^2*d^3 ≤ H) {j r : ℕ}
    (hj : d = r+m*j) (hw : walk b T H c m f r = true) : False := by
  induction f generalizing j r with
  | zero =>
    have h : r ≤ d := by omega
    have hle := Nat.mul_le_mul_left (c^2) (Nat.pow_le_pow_left h 3)
    simp only [walk,decide_eq_true_eq] at hw
    omega
  | succ f ih =>
    have h : r ≤ d := by omega
    have hle := (Nat.mul_le_mul_left (c^2) (Nat.pow_le_pow_left h 3)).trans hh
    simp only [walk,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,
      not_lt.mpr hle,false_or] at hw
    cases j with
    | zero =>
      simp only [Nat.mul_zero,Nat.add_zero] at hj
      rw [← hj,skip_false he hb hd] at hw
      simp [ht.not_ge] at hw
    | succ i =>
      rw [Nat.mul_succ] at hj
      exact ih (j:=i) (r:=r+m) (by omega) hw.2

def lane (b T H g m C f r u : ℕ) : Bool :=
  r.gcd b != 1 ||
    (u*(9*r^8) % b^3 == g % b^3 &&
      (List.range (C/b+1)).all fun j =>
        let c := r^3%b+b*j
        c%2 == 0 || C < c || walk b T H c m f (candidate b g u r c))

theorem unit {a b c d : ℕ} (he : c^2*d^3 = a^2*b^3+1) :
    (c*d%b).gcd b = 1 := by
  rw [← Nat.gcd_rec,Nat.gcd_comm]
  apply Nat.eq_one_of_dvd_one
  have hd := Nat.gcd_dvd_left (c*d) b
  have hb := Nat.gcd_dvd_right (c*d) b
  have hh : (c*d).gcd b ∣ c^2*d^3 := by
    rw [show c^2*d^3 = (c*d)*(c*d^2) by ring]
    exact dvd_mul_of_dvd_left hd _
  rw [he] at hh
  exact (Nat.dvd_add_right (dvd_mul_of_dvd_right (dvd_trans hb
    (dvd_pow_self b (by decide : 3 ≠ 0))) _)).mp hh

theorem lane_false {a b c d T H g m C f u : ℕ}
    (he : c^2*d^3 = a^2*b^3+1) (hb : 0 < b) (hc : c%2≠0) (hd : d%4=1)
    (ht : T < d) (hh : c^2*d^3 ≤ H) (hg : 0 < g) (hm : b^3 = g*m) (hC : c ≤ C)
    (hw : lane b T H g m C f (c*d%b) u = true) : False := by
  simp only [lane,unit he,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at hw
  have h := List.all_eq_true.mp hw.2 (c/b) (List.mem_range.mpr
    (Nat.lt_succ_of_le (Nat.div_le_div_right hC)))
  have heq : (c*d%b)^3%b + b*(c/b) = c := by
    rw [← (cubic he).1,Nat.mod_add_div]
  simp only [heq,hc,beq_iff_eq,Bool.or_eq_true,decide_eq_true_eq,
    not_lt.mpr hC,false_or] at h
  rw [candidate_eq he rfl hw.1 hg hm] at h
  exact walk_false he hb hd ht hh (Nat.mod_add_div d m).symm h

end Erdos364.Lift
