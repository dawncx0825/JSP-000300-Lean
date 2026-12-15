import JSP300.Sieve14Input
import JSP300.SieveFine

namespace Erdos364.Sieve.Mid
open Real Score

def sizeCut (b : ℕ) : ℕ := if 16384 ≤ b then 2 else if 16 ≤ b then 1 else 0

/-- A local improvement to the power of two in the bound for n b³. -/
def exponent (b : ℕ) : ℕ := 109 - (oddCut b + thirdCut b + sizeCut b)

lemma exp_identity (b : ℕ) :
    exponent b + (oddCut b + thirdCut b + sizeCut b) = 109 ∧ 96 ≤ exponent b := by
  unfold exponent oddCut thirdCut sizeCut
  split_ifs <;> omega

private lemma cut2 {n a b : ℕ} (f : Rep n a b) :
    fee2 (n.factorization 2)*log 2 + 0.17129*(oddCut b)*log 2 ≤ 0.76*log 2 := by
  have h : n.factorization 2=3 → 2 ∣ b := by
    intro he
    have hp : b.factorization 2 = 1 := by rw [f.val] at he; omega
    exact Nat.dvd_of_factorization_pos (by omega)
  unfold oddCut fee2
  split_ifs <;> first | tauto | norm_num <;> linarith [log_two_gt_d9]

private lemma cut3 {n a b : ℕ} (ht : Triple n) (f : Rep n a b) :
    fee3 (n.factorization 3)*log 3 + 0.17129*(thirdCut b)*log 2 ≤ 2.021*log 3 := by
  have h : 3 ∣ b → n.factorization 3 ≠ 0 := by
    intro hd
    apply Nat.ne_of_gt
    apply Nat.prime_three.factorization_pos_of_dvd (Nat.zero_lt_one.trans ht.big).ne'
    rw [f.eq]
    exact dvd_mul_of_dvd_right (dvd_pow hd (by decide)) _
  unfold thirdCut fee3
  split_ifs <;> first | tauto | norm_num <;> linarith [log_two_lt_d9,log_three_gt_d9]

private lemma size_log {b : ℕ} (hb : 0 < b) :
    10.12 + 0.76*log 2 + 2.021*log 3 + 0.17129*(sizeCut b)*log 2 <
      0.17129 * 109 * log 2 + 0.01803 * log b := by
  have he {k : ℕ} (hh : 2^k ≤ b) : (k:ℝ)*log 2 ≤ log b := by
    rw [← log_pow]
    exact log_le_log (by positivity) (by exact_mod_cast hh)
  unfold sizeCut
  split
  · rename_i hh
    have := he (k:=14) hh
    norm_num at this ⊢
    linarith [log_two_gt_d9,log_three_lt_d9]
  split
  · rename_i hh
    have := he (k:=4) hh
    norm_num at this ⊢
    linarith [log_two_gt_d9,log_three_lt_d9]
  norm_num
  linarith [log_two_gt_d9,log_three_lt_d9,log_nonneg (show (1:ℝ) ≤ b by exact_mod_cast hb)]

theorem tight {n a b : ℕ} (budget14 : Budget14) (ht : Triple n) (f : Rep n a b) :
    n*b^3 < 2^(exponent b) := by
  have hn := Nat.zero_lt_one.trans ht.big
  have hb := f.bpos
  have ha := f.apos
  have hL : log n + 3*log b < exponent b * log 2 := by
    rcases lt_or_ge (log n) 27.4 with he|he
    · have hbn : b^3 ≤ n := by rw [f.eq]; exact Nat.le_mul_of_pos_left _ (pow_pos ha _)
      have hh := log_le_log (by positivity : (0:ℝ)<(b:ℝ)^3)
        (by exact_mod_cast hbn : (b:ℝ)^3 ≤ n)
      rw [log_pow] at hh
      norm_num at hh
      have h96 : (96:ℝ) ≤ exponent b := by exact_mod_cast (exp_identity b).2
      linarith [log_two_gt_d9,mul_le_mul_of_nonneg_right h96 (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
    have heq : log n = 2*log a + 3*log b := by
      rw [f.eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,log_mul (by positivity) (by positivity),
        log_pow,log_pow]; norm_num
    have hex : (exponent b:ℝ) + (oddCut b + (thirdCut b:ℝ) + sizeCut b) = 109 := by
      exact_mod_cast (exp_identity b).1
    have hh := congrArg (fun x : ℝ => x*log 2) hex
    linarith only [budget14 ht f he,heq,hh,cut2 f,cut3 ht f,size_log hb]
  have hh : log (↑(n*b^3) : ℝ) < log ((2:ℝ)^exponent b) := by
    rw [Nat.cast_mul,Nat.cast_pow,log_mul (by positivity) (by positivity),log_pow,log_pow]
    norm_num
    exact hL
  exact_mod_cast (Real.log_lt_log_iff (by positivity) (by positivity)).mp hh

def limit (b : ℕ) := (2^(exponent b)-1)/b^3 + 1

theorem fine_bound {n a b : ℕ} (budget14 : Budget14) (ht : Triple n) (f : Rep n a b) :
    n+1 ≤ limit b := by
  have h := tight budget14 ht f
  exact Nat.add_le_add_right ((Nat.le_div_iff_mul_le (pow_pos f.bpos _)).mpr
    (by omega)) 1

theorem limit_le (b : ℕ) : limit b ≤ Sieve.limit b := by
  have he : exponent b ≤ Sieve.exponent b := by
    unfold exponent Sieve.exponent sizeCut Sieve.sizeCut
    split_ifs <;> omega
  exact Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le_sub_right
    (Nat.pow_le_pow_right (by decide : 0 < 2) he) 1)) 1

end Erdos364.Sieve.Mid
