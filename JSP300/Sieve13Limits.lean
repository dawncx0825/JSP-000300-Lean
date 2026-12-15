import JSP300.Sieve13Base
import JSP300.Sieve14Input
import JSP300.SieveRange

namespace Erdos364.Sieve.Lower
open Real
set_option maxHeartbeats 1200000

variable {a b n : ℕ}

private theorem threshold (budget : Budget14) (ht : Triple n) (f : Rep n a b)
    (ha2 : 2 ≤ a) (hb : 8192 ≤ b) {r s : ℝ} (hr : fee2 (n.factorization 2) ≤ r)
    (hs : fee3 (n.factorization 3) = s) {i j m : ℕ} (he : m = 2^i*3^j)
    (hcut : 10.12 + r*log 2 + s*log 3 <
      0.34258 * (i*log 2 + j*log 3) + 0.01803 * (13*log 2)) :
    a*b^3 < m := by
  have ha := f.apos
  have hb' := f.bpos
  have hbl : 13*log 2 ≤ log b := by
    have hl := log_le_log (by positivity : (0:ℝ)<2^13)
      (by exact_mod_cast (show 2^13 ≤ b from hb) : (2:ℝ)^13 ≤ b)
    rw [log_pow] at hl
    norm_num at hl
    exact hl
  have hL : 27.4 ≤ log n := by
    have hl := log_le_log (by norm_num : (0:ℝ)<2) (by exact_mod_cast ha2 : (2:ℝ) ≤ a)
    rw [f.eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
      log_mul (by positivity) (by positivity),log_pow,log_pow]
    norm_num
    linarith [log_two_gt_d9]
  have H := budget ht f hL
  rw [hs] at H
  have h2 := mul_le_mul_of_nonneg_right hr (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  by_contra! hn
  rw [he] at hn
  have hl := log_le_log (by positivity : (0:ℝ)<2^i*3^j)
    (by exact_mod_cast hn : (2:ℝ)^i*3^j ≤ a*(b:ℝ)^3)
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow,
    log_mul (by positivity) (by positivity),log_pow] at hl
  norm_num at hl
  linarith only [H,h2,hbl,hl,hcut]

theorem bound_ok (budget : Budget14) (ht : Triple n) (f : Rep n a b) (ha2 : 2 ≤ a) (hb : 8192 ≤ b) :
    a*b^3 < bound a b := by
  have h2 : ¬(a%2 ≠ 0 ∧ b%2 ≠ 0) := by
    have hd : 2 ∣ n := dvd_trans (by decide : 2 ∣ 4) ht.four
    rw [f.eq] at hd
    rcases Nat.prime_two.dvd_mul.mp hd with h|h <;>
      have := Nat.prime_two.dvd_of_dvd_pow h <;> omega
  have h3 : a*b%3=0 ↔ 3 ∣ n := by
    rw [← Nat.dvd_iff_mod_eq_zero,f.eq,Nat.prime_three.dvd_mul,Nat.prime_three.dvd_mul]
    exact ⟨Or.imp (fun e => dvd_pow e (by decide)) (fun e => dvd_pow e (by decide)),
      Or.imp Nat.prime_three.dvd_of_dvd_pow Nat.prime_three.dvd_of_dvd_pow⟩
  have h2c : n.factorization 2=2 → a%4=2 ∧ b%2=1 := by
    intro he
    refine ⟨two_in_a f he,?_⟩
    by_contra! hn
    have hpos := Nat.prime_two.factorization_pos_of_dvd f.bpos.ne' (show 2 ∣ b by omega)
    rw [f.val] at he
    omega
  have hor := three_in_two f
  have hc : fee2 (n.factorization 2) ≤
      if a%2=1 then 0.76 else if a%4=2 ∧ b%2=1 then 0.54 else 0.16 := by
    unfold fee2
    split_ifs <;> first | omega | norm_num
  have l2 := log_two_gt_d9
  have u2 := log_two_lt_d9
  have l3 := log_three_gt_d9
  have u3 := log_three_lt_d9
  rw [bound,ite_eq_right h2]
  by_cases hd : 3 ∣ n
  · have hpos := Nat.prime_three.factorization_pos_of_dvd
      (Nat.zero_lt_one.trans ht.big).ne' hd
    have hfee : fee3 (n.factorization 3) = 0.91 := by simp [fee3,hpos.ne']
    rw [ite_eq_left (h3.mpr hd)]
    split_ifs at hc ⊢
    · apply threshold budget ht f ha2 hb hc hfee (i:=4) (j:=28) (by decide)
      norm_num; linarith only [l2,u2,l3,u3]
    · apply threshold budget ht f ha2 hb hc hfee (i:=43) (j:=3) (by decide)
      norm_num; linarith only [l2,u2,l3,u3]
    · apply threshold budget ht f ha2 hb hc hfee (i:=7) (j:=25) (by decide)
      norm_num; linarith only [l2,u2,l3,u3]
  have hfee : fee3 (n.factorization 3) = 2.021 := by
    simp [fee3,Nat.factorization_eq_zero_of_not_dvd hd]
  rw [ite_eq_right (mt h3.mp hd),ite_eq_left (mod_nine ht f hd)]
  split_ifs at hc ⊢
  · apply threshold budget ht f ha2 hb hc hfee (i:=44) (j:=6) (by decide)
    norm_num; linarith only [l2,u2,l3,u3]
  · apply threshold budget ht f ha2 hb hc hfee (i:=18) (j:=22) (by decide)
    norm_num; linarith only [l2,u2,l3,u3]
  · apply threshold budget ht f ha2 hb hc hfee (i:=47) (j:=3) (by decide)
    norm_num; linarith only [l2,u2,l3,u3]

end Erdos364.Sieve.Lower
