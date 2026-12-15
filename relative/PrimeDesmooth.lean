/-
Adapted from OpenAI math d8a83e95,
OAI/NumberTheory/Beal/PrimeEstimate/Desmooth.lean, Apache License 2.0.
-/
import PrimeContour

namespace Erdos364.Relative.AP12
open Real Filter Chebyshev MeasureTheory
open OAI.NumberTheory.Beal.PrimeEstimate (Large error error_ii)
noncomputable section

variable {L x : ℝ}

def jointError (x : ℝ) := error x + twistedPsi x

def jointSmooth (x : ℝ) := ∫ t in 0..x, jointError t

lemma joint_ii (a b : ℝ) : IntervalIntegrable jointError volume a b :=
  (error_ii a b).add (twisted_integrable a b)

lemma joint_eq (x : ℝ) :
    jointSmooth x = OAI.NumberTheory.Beal.PrimeEstimate.smooth x + smooth x := by
  unfold jointSmooth jointError
  exact intervalIntegral.integral_add (error_ii _ _) (twisted_integrable _ _)

lemma error_change {s t : ℝ} (h : s ≤ t) :
    jointError s ≤ jointError t + (t-s)*exp t := by
  unfold jointError error
  have he : (s-t+1)*exp t ≤ exp s := by
    apply (mul_le_mul_of_nonneg_right (add_one_le_exp (s-t)) (exp_pos _).le).trans
    rw [← exp_add,sub_add_cancel]
  linarith [show ψ (exp s)+twistedPsi s ≤ ψ (exp t)+twistedPsi t from twist_mono h]

lemma desmooth {d B : ℝ} (hd : 0 < d)
    (hb : ∀ t ∈ Set.Icc (x-d) (x+d), |jointSmooth t| ≤ d*B) :
    |jointError x| ≤ 2*B + d*exp (x+d) := by
  let D := d*exp (x+d)
  have e (a b : ℝ) : ∫ t in a..b, jointError t = jointSmooth b - jointSmooth a :=
    (eq_sub_iff_add_eq'.mpr
      (intervalIntegral.integral_add_adjacent_intervals (joint_ii _ _) (joint_ii _ _)))
  have hl : x-d ≤ x := by linarith
  have hr : x ≤ x+d := by linarith
  have hx := abs_le.mp (hb x ⟨hl,hr⟩)
  apply abs_le.mpr
  constructor
  · have h : (∫ t in x-d..x, jointError t) ≤ ∫ _t : ℝ in x-d..x, jointError x + D :=
      intervalIntegral.integral_mono_on hl (joint_ii _ _) intervalIntegrable_const
        (fun t ht => (error_change ht.2).trans (add_le_add le_rfl
          (mul_le_mul (by linarith [ht.1]) (exp_le_exp.mpr hr) (exp_pos _).le hd.le)))
    rw [e, intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul] at h
    change -(2*B+D) ≤ _
    apply le_of_mul_le_mul_left _ hd
    linarith [(abs_le.mp (hb _ ⟨le_rfl,hl.trans hr⟩)).2]
  · have h : (∫ _t : ℝ in x..x+d, jointError x - D) ≤ ∫ t in x..x+d, jointError t :=
      intervalIntegral.integral_mono_on hr intervalIntegrable_const (joint_ii _ _)
        (fun t ht => sub_le_iff_le_add.mpr ((error_change ht.1).trans (add_le_add le_rfl
          (mul_le_mul (by linarith [ht.2]) (exp_le_exp.mpr ht.2) (exp_pos _).le hd.le))))
    rw [e, intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at h
    change _ ≤ 2*B+D
    apply le_of_mul_le_mul_left _ hd
    linarith [(abs_le.mp (hb _ ⟨hl.trans hr,le_rfl⟩)).2]

lemma joint_estimate (h : Large L) (hs : Safe L) (hx : x = 10^12 * L^2) :
    |jointError x| ≤ 5 * exp (x - 2*L) := by
  have hL := h.one
  have hd : exp (-3*L) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  apply (desmooth (exp_pos (-3*L)) (B := 2*exp (x-2*L)) ?_).trans
  · rw [← exp_add]
    linarith [exp_le_exp.mpr (show -3*L + (x + exp (-3*L)) ≤ x - 2*L by linarith)]
  rintro t ⟨hl,hr⟩
  rw [joint_eq]
  apply (abs_add_le _ _).trans
  have ha : 10^11 * L^2 ≤ t := by nlinarith
  have hb : t ≤ 10^13 * L^2 := by nlinarith
  refine (add_le_add (OAI.NumberTheory.Beal.PrimeEstimate.smooth_bound h ha hb)
    (smooth_bound h hs ha hb)).trans ?_
  rw [← two_mul,mul_left_comm,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num)

theorem twist_estimate (h : Large L) (hs : Safe L) (hx : x = 10^12 * L^2) :
    |twistedPsi x| ≤ 8 * exp (x - 2*L) := by
  have h1 := abs_le.mp (joint_estimate h hs hx)
  have h2 := abs_le.mp (ordinary_psi h hx)
  unfold jointError at h1
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end
end Erdos364.Relative.AP12
