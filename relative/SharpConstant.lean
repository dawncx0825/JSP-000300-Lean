/-
The lower bounds for log(2π) and log 7 follow JSP300.Interval.
The former is adapted from OpenAI math d8a83e95, Apache 2.0,
OAI/NumberTheory/Beal/Cyclic/BridgeStability.lean.
-/
import RelativePsi
import JSP300.Sieve14Input
import JSP300.FrameError

namespace Erdos364.Relative
open Real
noncomputable section

theorem sharp_theta : OAI.NumberTheory.Beal.Spectral.theta band ≤ -0.9922 := by
  have h := theta
  have ht := Score.theta_upper
  unfold Score.theta at h ht
  rw [log_div (by norm_num) (by norm_num), log_mul (by positivity) (by positivity), log_exp] at h ht
  have h8 := log_pow (2:ℝ) 3
  norm_num at h8
  have hπ : 1.83787 ≤ log (2 * π) := by
    have hl : log ((2:ℝ)^37 * (1+0.08743)) ≤ log ((2 * π)^14) :=
      log_le_log (by positivity)
        ((show _ ≤ (6.28318:ℝ)^14 by norm_num).trans
          (pow_le_pow_left₀ (by positivity) (by linarith [pi_gt_d6]) _))
    rw [log_mul (by positivity) (by positivity), log_pow, log_pow] at hl
    linarith only [hl, log_two_gt_d9, le_log_one_add_of_nonneg (x := 0.08743) (by norm_num)]
  have h7 : 1.94590 ≤ log 7 := by
    have hl : log ((2:ℝ)^87 * (1+0.0195995)) ≤ log ((7:ℝ)^31) :=
      log_le_log (by positivity) (by norm_num)
    rw [log_mul (by positivity) (by positivity), log_pow, log_pow] at hl
    linarith only [hl, log_two_gt_d9, le_log_one_add_of_nonneg (x := 0.0195995) (by norm_num)]
  linarith only [h,ht,h8,hπ,h7,log_two_lt_d9]

def SharpIndex : Prop :=
  ∀ n : ℕ, Triple n → 27.4 ≤ log n → ∃ (k : ℕ) (W : ℝ), 2 ≤ k ∧ k ≤ 12 ∧
    W ≤ 2/√3*log n ∧
    Score.total n ≤ (7/√3)*(2*Score.splitHeight n + log ((k:ℝ)/2) + log 8 + log 12 +
      4*OAI.NumberTheory.Beal.Spectral.theta band) + 2*ArchRoot.allowance n k*W

open Score

theorem sharp_upper {n : ℕ} (idx : SharpIndex) (h : Triple n) (hl : 27.4 ≤ log n) :
    total n ≤ 0.674 * log n + 10.12 := by
  obtain ⟨k,W,hk,hk',hw,he⟩ := idx n h hl
  have hR : (7:ℝ) / √3 ≤ 4.042 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [root_bounds.1]
  have h8 : log 8 = 3 * log 2 := by
    rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]; norm_num
  have h72 : log 6 + log 12 = 3*log 2 + 2*log 3 := by
    rw [← log_mul (by norm_num) (by norm_num),show (6:ℝ)*12 = 8*3^2 by norm_num,
      Real.log_mul (by norm_num) (by norm_num),Real.log_pow, h8]; norm_num
  have hu : total n ≤ (7/√3) * ((log n + log 2)/6 + 0.00009 + (log 6 + log 12)
      + log 8 - 4*0.9922) := by
    have hpos : (0:ℝ) ≤ 7/√3 := by positivity
    linarith only [he,ArchRoot.allowance_cost h.big hl hk hk' hw,
      mul_le_mul_of_nonneg_left (split_bound h.big hl) hpos,
      mul_le_mul_of_nonneg_left sharp_theta hpos]
  rw [h72,h8] at hu
  apply le_trans hu
  apply le_trans (mul_le_mul_of_nonneg_right hR ?_)
  · linarith [log_two_lt_d9,log_three_lt_d9]
  · linarith [log_two_gt_d9,log_three_gt_d9]

theorem budget_of_sharp (idx : SharpIndex) : Sieve.Budget14 := by
  intro n a b h f hl
  have hpa := f.apos
  have hpb := f.bpos
  have hn : log n = 2*log a + 3*log b := by
    rw [f.eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,log_mul (by positivity) (by positivity),
      log_pow,log_pow]; norm_num
  linarith only [hn,Sieve.lower_sieve h f,sharp_upper idx h hl]

end
end Erdos364.Relative
