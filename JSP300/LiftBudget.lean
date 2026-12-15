import JSP300.ThreeBudget
import JSP300.Sieve14Tight

namespace Erdos364.Lift
open Sieve Three Real
variable {n a b c d : ℕ}

def rare (b : ℕ) := (2^98-1)/b^3+1

theorem rare_all (budget : Three.Budget) (ht : Triple n) (f : Rep n a b)
    (hr : 3 ∣ n ∨ 27 ∣ n+1) : n+1 ≤ rare b := by
  have hn := Nat.zero_lt_one.trans ht.big
  have hb := f.bpos
  have hx := log_nonneg (show (1:ℝ) ≤ b by exact_mod_cast hb)
  have h : log n + 3*log b < 98*log 2 := by
    rcases lt_or_ge (log n) 27.4 with h|h
    · have hbn : b^3 ≤ n := by rw [f.eq]; exact Nat.le_mul_of_pos_left _ (pow_pos f.apos _)
      have hh := log_le_log (by positivity : (0:ℝ)<b^3)
        (by exact_mod_cast hbn : (b:ℝ)^3 ≤ n)
      rw [log_pow] at hh
      norm_num at hh
      linarith [log_two_gt_d9]
    have H := budget_log budget ht f h
    have h2 : fee2 (n.factorization 2) * log 2 ≤ 0.76 * log 2 := by
      unfold fee2; split_ifs <;> linarith [log_two_gt_d9]
    have h3 : fee3 (n.factorization 3)*log 3 - rebate n ≤ 0.91 * log 3 := by
      rcases hr with h3|h3
      · have hn3 := Nat.prime_three.factorization_pos_of_dvd hn.ne' h3
        rw [fee3,ite_eq_right hn3.ne']
        have hr' : 0 ≤ rebate n := by unfold rebate; split <;> norm_num
        linarith
      · rw [rebate,ite_eq_left (dvd_mul_of_dvd_right h3 _)]
        unfold fee3; split <;> linarith [log_three_lt_d9]
    linarith only [H,h2,h3,hx,log_two_gt_d9,log_three_lt_d9]
  have hlog : log (↑(n*b^3) : ℝ) < log ((2:ℝ)^98) := by
    rw [Nat.cast_mul,Nat.cast_pow,log_mul (by positivity) (by positivity),log_pow,log_pow]
    norm_num
    exact h
  have hh : n*b^3 < 2^98 := by
    exact_mod_cast (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog
  exact Nat.add_le_add_right ((Nat.le_div_iff_mul_le (pow_pos hb _)).mpr (by omega)) 1

theorem rare_size (budget : Three.Budget) (ht : Triple n) (f : Rep n a b)
    (_hl : 16 ≤ b) (hr : 3 ∣ n ∨ 27 ∣ n+1) : n+1 ≤ rare b :=
  rare_all budget ht f hr

def preferred (b c : ℕ) : Prop :=
  if b%3=0 then c%9=1 ∨ c%9=8
  else if b%3=1 then c%9=4 ∨ c%9=5
  else c%9=3 ∨ c%9=6

theorem congruence (ht : Triple n) (f : Rep n a b) (s : Rep (n+1) c d) :
    preferred b c ∨ (b%3≠0 ∧ (3 ∣ n ∨ 27 ∣ n+1)) := by
  have h9 : 3 ∣ n → 9 ∣ n := powerful_iff.mp ht.mid 3 Nat.prime_three
  have hl : 3 ∣ n-1 → 9 ∣ n-1 := powerful_iff.mp ht.left 3 Nat.prime_three
  have hr : 3 ∣ n+1 → 9 ∣ n+1 := powerful_iff.mp ht.right 3 Nat.prime_three
  have hs : (c%9)^2*(d%9)^3%9 = (n+1)%9 := by
    rw [s.eq,Nat.mul_mod,Nat.mul_mod (c^2),← Nat.pow_mod,← Nat.pow_mod]
  have hd : 3 ∣ d → 27 ∣ n+1 := by
    intro h
    rw [s.eq]; exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h 3) _
  have hc : 9 ∣ c → 27 ∣ n+1 := by
    intro h
    rw [s.eq]; exact dvd_mul_of_dvd_left
      (dvd_trans (by decide : 27 ∣ 9^2) (pow_dvd_pow_of_dvd h 2)) _
  have hres : n%3=0 ∨ n%3=b%3 := by
    have hh : ∀ i j : Fin 3, (i.val^2*j.val^3)%3 = 0 ∨ (i.val^2*j.val^3)%3 = j.val :=
      by decide +kernel
    have he : (a%3)^2*(b%3)^3%3=n%3 := by
      rw [f.eq,Nat.mul_mod,Nat.mul_mod (a^2),← Nat.pow_mod,← Nat.pow_mod]
    have ha := hh ⟨a%3,by omega⟩ ⟨b%3,by omega⟩
    dsimp only at ha
    rwa [he] at ha
  have ht9 : ∀ i j : Fin 9,
      ((i.val^2*j.val^3)%9=1 → i.val=1 ∨ i.val=8) ∧
      ((i.val^2*j.val^3)%9=2 → i.val=4 ∨ i.val=5) ∧
      ((i.val^2*j.val^3)%9=0 → ¬3 ∣ j.val → i.val≠0 → i.val=3 ∨ i.val=6) :=
    by decide +kernel
  have ht' := ht9 ⟨c%9,by omega⟩ ⟨d%9,by omega⟩
  dsimp only at ht'
  rw [hs] at ht'
  have := ht.big
  unfold preferred
  split_ifs <;> omega

end Erdos364.Lift
