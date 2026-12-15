import JSP300.ThreeBudget

/-! Rational upper bounds for n b³.  The denominator is kept through
the final division so that no integer rounding losses accumulate. -/
namespace Erdos364.Three
open Real Sieve

private def p (b : ℕ) : ℕ :=
  if 2 ∣ b then (if 16 ≤ b then 114 else 111) else (if 16 ≤ b then 108 else 105)
private def q (b : ℕ) : ℕ :=
  if 2 ∣ b then 0 else if 16 ≤ b then 0 else 1
private def r (b : ℕ) : ℕ :=
  if 2 ∣ b then (if 16 ≤ b then 4 else 2) else (if 16 ≤ b then 1 else 0)
private def x (b : ℕ) : ℕ := if 3 ∣ b then 3 else 0
private def y (b : ℕ) : ℕ := if 3 ∣ b then 15 else 0

def limit (b : ℕ) :=
  (2^(p b)*3^(q b+x b)-1)/(2^(y b)*3^(r b)*b^3)+1

private noncomputable def mainLog (b : ℕ) : ℝ := p b * log 2 + q b * log 3 - r b * log 3
private noncomputable def cutLog (b : ℕ) : ℝ := y b * log 2 - x b * log 3
private def twoPay (b : ℕ) : ℝ := if 2 ∣ b then 0.76 else 0.54

variable {n a b : ℕ}

private lemma two_pay (f : Rep n a b) :
    fee2 (n.factorization 2)*log 2 ≤ twoPay b * log 2 := by
  have h : n.factorization 2 = 3 → 2 ∣ b := by
    intro he
    have hp : b.factorization 2 = 1 := by rw [f.val] at he; omega
    exact Nat.dvd_of_factorization_pos (by omega)
  unfold fee2 twoPay
  split_ifs <;> first | tauto | (norm_num; linarith [log_two_gt_d9])

private lemma three_pay (ht : Triple n) (f : Rep n a b) :
    fee3 (n.factorization 3)*log 3 + 0.171714*cutLog b ≤ 2.021*log 3 := by
  have h : 3 ∣ b → n.factorization 3 ≠ 0 := by
    intro hd
    apply Nat.ne_of_gt
    apply Nat.prime_three.factorization_pos_of_dvd (Nat.zero_lt_one.trans ht.big).ne'
    rw [f.eq]
    exact dvd_mul_of_dvd_right (dvd_pow hd (by decide)) _
  unfold fee3 cutLog x y
  split_ifs <;> first | tauto | (norm_num <;> linarith [log_two_lt_d9,log_three_gt_d9])

private lemma cost (f : Rep n a b) (hl : 5 ≤ b) :
    10.1155 + twoPay b * log 2 + 2.021 * log 3 <
      0.171714 * mainLog b + 0.016758 * log b := by
  have hb := f.bpos
  have h2 := log_two_gt_d9
  have h2' := log_two_lt_d9
  have h3 := log_three_gt_d9
  have h3' := log_three_lt_d9
  by_cases he : 2 ∣ b
  · by_cases h : 16 ≤ b
    · have h20 : 20 ≤ b := by
        have h16 : b ≠ 16 := by
          rintro rfl
          have hh := Nat.isUnit_iff.mp (f.sf 2 (by decide))
          omega
        have h18 : b ≠ 18 := by
          rintro rfl
          have hh := Nat.isUnit_iff.mp (f.sf 3 (by decide))
          omega
        omega
      have hpow : 2^17 ≤ b^4 := (show 2^17 ≤ (20:ℕ)^4 by decide).trans (Nat.pow_le_pow_left h20 _)
      have hx := log_le_log (by positivity : (0:ℝ)<2^17)
        (by exact_mod_cast hpow : (2:ℝ)^17 ≤ (b:ℝ)^4)
      rw [log_pow,log_pow] at hx
      norm_num [twoPay,mainLog,p,q,r,he,h] at hx ⊢
      linarith
    have h6 : 2*3 ≤ b := by omega
    have hx := log_le_log (by norm_num : (0:ℝ)<2*3)
      (by exact_mod_cast h6 : (2:ℝ)*3 ≤ b)
    rw [log_mul (by norm_num) (by norm_num)] at hx
    norm_num [twoPay,mainLog,p,q,r,he,h]
    linarith
  by_cases h : 16 ≤ b
  · have hx := log_le_log (by positivity : (0:ℝ)<2^4)
      (by exact_mod_cast h : (2:ℝ)^4 ≤ b)
    rw [log_pow] at hx
    norm_num [twoPay,mainLog,p,q,r,he,h] at hx ⊢
    linarith
  have h9 : 3^2 ≤ 2*b := by omega
  have hx := log_le_log (by positivity : (0:ℝ)<3^2)
    (by exact_mod_cast h9 : (3:ℝ)^2 ≤ 2*b)
  rw [log_pow,log_mul (by norm_num) (by positivity)] at hx
  norm_num [twoPay,mainLog,p,q,r,he,h] at hx ⊢
  linarith

private lemma log_tight (budget : Budget) (ht : Triple n) (f : Rep n a b)
    (hl : 5 ≤ b) (hu : b < 16384) :
    log n + 3*log b < mainLog b - cutLog b := by
  rcases lt_or_ge (log n) 27.4 with hh|hh
  · have hb : log b ≤ log ((2:ℝ)^14) := log_le_log (by positivity)
      (by exact_mod_cast hu.le : (b:ℝ) ≤ 2^14)
    rw [log_pow] at hb
    norm_num at hb
    have h0 : 100 * log 2 ≤ mainLog b := by
      unfold mainLog p q r
      split_ifs <;> norm_num <;> linarith [log_two_gt_d9,log_three_lt_d9,log_three_gt_d9]
    have h1 : cutLog b ≤ 15 * log 2 := by
      unfold cutLog x y
      split <;> norm_num <;> linarith [log_two_gt_d9,log_three_gt_d9]
    linarith [log_two_gt_d9]
  have hr : 0 ≤ rebate n := by unfold rebate; split <;> norm_num
  linarith only [budget_log budget ht f hh,cost f hl,hr,two_pay f,three_pay ht f]

theorem tight (budget : Budget) (ht : Triple n) (f : Rep n a b)
    (hl : 5 ≤ b) (hu : b < 16384) : n+1 ≤ limit b := by
  have hn := Nat.zero_lt_one.trans ht.big
  have hb := f.bpos
  have hx : log ((n:ℝ)*(2^(y b)*3^(r b)*b^3)) < log ((2:ℝ)^(p b)*3^(q b+x b)) := by
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_pow,log_pow,log_pow,log_pow,Nat.cast_add]
    have hh := log_tight budget ht f hl hu
    unfold mainLog cutLog at hh
    norm_num
    linarith only [hh]
  have hh : n*(2^(y b)*3^(r b)*b^3) < 2^(p b)*3^(q b+x b) := by
    exact_mod_cast (Real.log_lt_log_iff (by positivity) (by positivity)).mp hx
  exact Nat.add_le_add_right ((Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)) 1

#print axioms tight
end Erdos364.Three
