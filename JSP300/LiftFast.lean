import JSP300.LiftJump
import JSP300.CubicBridge

namespace Erdos364.Lift
open Sieve

def sweep (b T H g m f r u step : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, c =>
    walk b T H c m f (candidate b g u r c) &&
    sweep b T H g m f r u step k (c+step)

def scan (b T H g m f r u step C first : ℕ) : Bool :=
  C < first || sweep b T H g m f r u step ((C-first)/step+1) first

theorem sweep_get {b T H g m f r u step k first i : ℕ}
    (hs : sweep b T H g m f r u step k first = true) (hi : i < k) :
    let c := first + step*i
    walk b T H c m f (candidate b g u r c) = true := by
  induction k generalizing i first with
  | zero => omega
  | succ k ih =>
    rw [sweep,Bool.and_eq_true] at hs
    cases i with
    | zero => simpa only [Nat.mul_zero,Nat.add_zero] using hs.1
    | succ i =>
      have h := ih hs.2 (Nat.lt_of_succ_lt_succ hi)
      rwa [show first+step+step*i=first+step*(i+1) by ring] at h

theorem scan_get {b T H g m f r u step C first i c : ℕ}
    (hs : scan b T H g m f r u step C first = true) (hp : 0 < step)
    (hc : c = first + step*i) (hl : c ≤ C) :
    walk b T H c m f (candidate b g u r c) = true := by
  have hh : first ≤ C := by omega
  simp only [scan,Bool.or_eq_true,decide_eq_true_eq,not_lt.mpr hh,false_or] at hs
  rw [hc]
  exact sweep_get hs (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hp).mpr
    (by rw [Nat.mul_comm]; omega)))

def fast (b T H g m C L f k p q r u : ℕ) : Bool :=
  let x := r^3%b
  let j := off p x
  let l := off q x
  r.gcd b != 1 || (u*(9*r^8) % b^3 == g % b^3 &&
    (b%3 == 0 || scan b T (rare b) g m f r u b L x) &&
    scan b T H g m f r u (b*k) C (x+b*j) &&
    (j == l || scan b T H g m f r u (b*k) C (x+b*l)))

theorem fast_false {a b c d T H g m C L f k p q u : ℕ}
    (he : c^2*d^3 = a^2*b^3+1) (hb : 0 < b) (hc : c%2≠0) (hd : d%4=1)
    (ht : T < d) (hh : c^2*d^3 ≤ H) (hg : 0 < g) (hm : b^3 = g*m) (hC : c ≤ C)
    (hp : preferred b c ∨ b%3≠0 ∧ c ≤ L ∧ c^2*d^3 ≤ rare b) (hk : 0 < k) (hgate : gate b k p q = true)
    (hw : fast b T H g m C L f k p q (c*d%b) u = true) : False := by
  let r := c*d%b
  let x := r^3%b
  have hx : x = c%b := (cubic he).1.symm
  simp only [fast,unit he,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,
    Bool.or_eq_true,beq_iff_eq] at hw
  obtain ⟨⟨⟨hinv,low⟩,left⟩,right⟩ := hw
  have reject {G : ℕ} (hG : c^2*d^3 ≤ G)
      (ha : walk b T G c m f (candidate b g u r c) = true) : False := by
    rw [candidate_eq he rfl hinv hg hm] at ha
    exact walk_false he hb hd ht hG (Nat.mod_add_div d m).symm ha
  rcases hp with hp|⟨h3,hl,hG⟩
  · apply reject hh
    rcases uncovered hgate hc hp with h|h
    · exact scan_get left (Nat.mul_pos hb hk) (progression hx (by rw [← (cubic he).1]; exact h)) hC
    · rcases right with heq|hr
      · rw [heq] at left
        exact scan_get left (Nat.mul_pos hb hk) (progression hx (by rw [← (cubic he).1]; exact h)) hC
      exact scan_get hr (Nat.mul_pos hb hk) (progression hx (by rw [← (cubic he).1]; exact h)) hC
  · have hh' : c = x+b*(c/b) := by rw [hx,Nat.mod_add_div]
    exact reject hG (scan_get (low.resolve_left h3) hb hh' hl)

end Erdos364.Lift
