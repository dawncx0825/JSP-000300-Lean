import JSP300.SieveScore

namespace Erdos364.Three
open Real Sieve

def rebate (n : ℕ) : ℝ := if 27 ∣ (n-1)*(n+1) then 2.21999 else 0

def Budget : Prop :=
  ∀ {n a b : ℕ}, Triple n → Rep n a b → 27.4 ≤ log n →
    0.343428 * log a + 1.047042 * log b + rebate n ≤
    10.1155 + fee2 (n.factorization 2) * log 2 + fee3 (n.factorization 3) * log 3

variable {n a b : ℕ}

lemma budget_log (hb : Budget) (h : Triple n) (f : Rep n a b) (hl : 27.4 ≤ log n) :
    0.171714 * log n + 0.5319 * log b + rebate n ≤
    10.1155 + fee2 (n.factorization 2) * log 2 + fee3 (n.factorization 3) * log 3 := by
  have hpa := f.apos
  have hpb := f.bpos
  have hn : log n = 2*log a + 3*log b := by
    rw [f.eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,log_mul (by positivity) (by positivity),
      log_pow,log_pow]; norm_num
  linarith only [hb h f hl,hn]

def bits2 (a n : ℕ) : ℕ :=
  if 27 ∣ n+1 then (if 2 ∣ a then 83 else 87)
  else if 3 ∣ a then (if 2 ∣ a then 92 else 95)
  else (if 2 ∣ a then 102 else 105)

def bits3 (a : ℕ) : ℕ := if 4 ∣ a then 90 else 92

private lemma bound_of_log {e : ℕ} (h : Triple n) (he : 40 ≤ e)
    (hL : 27.4 ≤ log n → log n < e*log 2) : n < 2^e := by
  have hn := Nat.zero_lt_one.trans h.big
  have he' : (40:ℝ) ≤ e := by exact_mod_cast he
  have ht : log n < log ((2:ℝ)^e) := by
    rw [log_pow]
    rcases lt_or_ge (log n) 27.4 with hl|hl
    · linarith [mul_le_mul_of_nonneg_right he' (log_nonneg (by norm_num : (1:ℝ) ≤ 2)),log_two_gt_d9]
    exact hL hl
  exact_mod_cast (Real.log_lt_log_iff (by positivity) (by positivity)).mp ht

private lemma fee3_dvd (h : Triple n) (hd : 3 ∣ n) :
    fee3 (n.factorization 3) = 0.91 := by
  have he := Nat.prime_three.factorization_pos_of_dvd (Nat.zero_lt_one.trans h.big).ne' hd
  exact ite_eq_right he.ne'

private lemma fee3_max (n : ℕ) : fee3 (n.factorization 3)*log 3 ≤ 2.021*log 3 := by
  unfold fee3; split <;> linarith [log_three_gt_d9]

private lemma fee2_two (f : Rep n a 2) :
    fee2 (n.factorization 2) = if 2 ∣ a then 0.16 else 0.76 := by
  rw [f.val,Nat.Prime.factorization_self Nat.prime_two]
  unfold fee2
  by_cases he : 2 ∣ a
  · have hv := Nat.prime_two.factorization_pos_of_dvd f.apos.ne' he
    split_ifs <;> first | rfl | omega
  · rw [Nat.factorization_eq_zero_of_not_dvd he,ite_eq_right he]
    norm_num

theorem height_two (hb : Budget) (h : Triple n) (f : Rep n a 2) :
    n < 2^(bits2 a n) := by
  apply bound_of_log h (by unfold bits2; split_ifs <;> decide)
  intro hl
  have ht := budget_log hb h f hl
  rw [fee2_two f,Nat.cast_ofNat] at ht
  have h2 := log_two_gt_d9
  have h3 := log_three_lt_d9
  have hx := fee3_max n
  unfold bits2
  split
  · rename_i hd
    rw [rebate,ite_eq_left (dvd_mul_of_dvd_right hd _)] at ht
    split <;> rename_i hh <;> simp only [hh,ite_true,ite_false] at ht <;>
      norm_num <;> linarith
  have hr : 0 ≤ rebate n := by unfold rebate; split <;> norm_num
  split
  · rename_i hd
    rw [fee3_dvd h (by rw [f.eq]; exact dvd_mul_of_dvd_left (dvd_pow hd (by decide)) _)] at ht
    split <;> rename_i hh <;> simp only [hh,ite_true,ite_false] at ht <;>
      norm_num <;> linarith
  split <;> rename_i hh <;> simp only [hh,ite_true,ite_false] at ht <;>
    norm_num <;> linarith

theorem height_three (hb : Budget) (h : Triple n) (f : Rep n a 3) :
    n < 2^(bits3 a) := by
  apply bound_of_log h (by unfold bits3; split <;> decide)
  intro hl
  have ht := budget_log hb h f hl
  rw [fee3_dvd h (by rw [f.eq]; exact dvd_mul_of_dvd_right (dvd_pow_self 3 (by decide)) _),
    Nat.cast_ofNat] at ht
  have hr : 0 ≤ rebate n := by unfold rebate; split <;> norm_num
  have he : n.factorization 2 = 2 * a.factorization 2 := by
    rw [f.val,Nat.factorization_eq_zero_of_not_dvd (by decide : ¬2 ∣ 3)]
    omega
  rw [he,fee2,ite_eq_right (by omega : 2 * a.factorization 2 ≠ 3)] at ht
  unfold bits3
  split
  · rename_i hd
    have hv := (Nat.prime_two.pow_dvd_iff_le_factorization f.apos.ne').mp
      (show 2^2 ∣ a from hd)
    rw [ite_eq_right (by omega : 2 * a.factorization 2 ≠ 2)] at ht
    norm_num; linarith [log_two_gt_d9,log_three_lt_d9]
  split at ht <;> norm_num <;> linarith [log_two_gt_d9,log_three_lt_d9]

end Erdos364.Three
