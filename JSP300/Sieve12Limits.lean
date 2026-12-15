import JSP300.Sieve12Base
import JSP300.Sieve14Input
import JSP300.SieveRange
import JSP300.ThreeBudget

namespace Erdos364.Sieve.Twelve
open Real
set_option maxHeartbeats 1800000

theorem budget14 (budget : Three.Budget) : Budget14 := by
  intro n a b ht f hl
  have ha := log_nonneg (show (1:ℝ) ≤ a by exact_mod_cast f.apos)
  have hb := log_nonneg (show (1:ℝ) ≤ b by exact_mod_cast f.bpos)
  have hr : 0 ≤ Three.rebate n := by unfold Three.rebate; split <;> norm_num
  linarith only [budget ht f hl,ha,hb,hr]

variable {a b n : ℕ}

private theorem threshold (budget : Three.Budget) (ht : Triple n) (f : Rep n a b)
    (hb : 4096 ≤ b) (hu : b < 8192) {r s t : ℝ} (hr : fee2 (n.factorization 2) ≤ r)
    (hs : fee3 (n.factorization 3) = s) (ht' : t ≤ Three.rebate n)
    {i j m : ℕ} (he : m = 2^i*3^j) (hsmall : 3*8192^3 < m)
    (hcut : 10.1155 + r*log 2 + s*log 3 <
      0.343428 * (i*log 2 + j*log 3) + 0.016758 * (12*log 2) + t) :
    a*b^3 < m := by
  rcases lt_or_ge a 4 with ha4|ha4
  · exact (Nat.mul_le_mul (show a ≤ 3 by omega) (Nat.pow_le_pow_left hu.le 3)).trans_lt hsmall
  have ha := f.apos
  have hb' := f.bpos
  have hbl : 12*log 2 ≤ log b := by
    have hl := log_le_log (by positivity : (0:ℝ)<2^12)
      (by exact_mod_cast (show 2^12 ≤ b from hb) : (2:ℝ)^12 ≤ b)
    rw [log_pow] at hl
    norm_num at hl
    exact hl
  have hL : 27.4 ≤ log n := by
    have hl := log_le_log (by norm_num : (0:ℝ)<2^2)
      (by exact_mod_cast (show 2^2 ≤ a from ha4) : (2:ℝ)^2 ≤ a)
    rw [log_pow] at hl
    rw [f.eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
      log_mul (by positivity) (by positivity),log_pow,log_pow]
    norm_num at hl ⊢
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
  linarith only [H,h2,hbl,hl,hcut,ht']

lemma rebate_near (f : Rep n a b) (h : near a b) : 2.21999 ≤ Three.rebate n := by
  unfold near at h
  rw [← f.eq] at h
  have h27 : 27 ∣ (n-1)*(n+1) := by
    rcases h with h|h
    · exact dvd_mul_of_dvd_left (by omega : 27 ∣ n-1) _
    · exact dvd_mul_of_dvd_right (by omega : 27 ∣ n+1) _
  rw [Three.rebate,ite_eq_left h27]

theorem bound_ok (budget : Three.Budget) (ht : Triple n) (f : Rep n a b)
    (hb : 4096 ≤ b) (hu : b < 8192) : a*b^3 < bound a b := by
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
  have hzero : 0 ≤ Three.rebate n := by unfold Three.rebate; split <;> norm_num
  by_cases hd : 3 ∣ n
  · have hpos := Nat.prime_three.factorization_pos_of_dvd
      (Nat.zero_lt_one.trans ht.big).ne' hd
    have hfee : fee3 (n.factorization 3) = 0.91 := by simp [fee3,hpos.ne']
    rw [ite_eq_left (h3.mpr hd),select]
    split_ifs at hc ⊢
    · apply threshold budget ht f hb hu hc hfee hzero (i:=42) (j:=4) (by decide) (by decide)
      norm_num; linarith only [l2,u2,l3,u3]
    · apply threshold budget ht f hb hu hc hfee hzero (i:=16) (j:=20) (by decide) (by decide)
      norm_num; linarith only [l2,u2,l3,u3]
    · apply threshold budget ht f hb hu hc hfee hzero (i:=45) (j:=1) (by decide) (by decide)
      norm_num; linarith only [l2,u2,l3,u3]
  have hfee : fee3 (n.factorization 3) = 2.021 := by
    simp [fee3,Nat.factorization_eq_zero_of_not_dvd hd]
  rw [ite_eq_right (mt h3.mp hd),ite_eq_left (mod_nine ht f hd)]
  by_cases hh : near a b
  · have hh' := rebate_near f hh
    rw [ite_eq_left hh,select]
    split_ifs at hc ⊢
    · apply threshold budget ht f hb hu hc hfee hh' (i:=41) (j:=2) (by decide) (by decide)
      norm_num; linarith only [l2,u2,l3,u3]
    · apply threshold budget ht f hb hu hc hfee hh' (i:=34) (j:=6) (by decide) (by decide)
      norm_num; linarith only [l2,u2,l3,u3]
    · apply threshold budget ht f hb hu hc hfee hh' (i:=25) (j:=11) (by decide) (by decide)
      norm_num; linarith only [l2,u2,l3,u3]
  rw [ite_eq_right hh,select]
  split_ifs at hc ⊢
  · apply threshold budget ht f hb hu hc hfee hzero (i:=17) (j:=23) (by decide) (by decide)
    norm_num; linarith only [l2,u2,l3,u3]
  · apply threshold budget ht f hb hu hc hfee hzero (i:=37) (j:=10) (by decide) (by decide)
    norm_num; linarith only [l2,u2,l3,u3]
  · apply threshold budget ht f hb hu hc hfee hzero (i:=1) (j:=32) (by decide) (by decide)
    norm_num; linarith only [l2,u2,l3,u3]

end Erdos364.Sieve.Twelve
