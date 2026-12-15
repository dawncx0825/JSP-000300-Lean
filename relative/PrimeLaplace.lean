/-
Adapted from OpenAI math d8a83e95,
OAI/NumberTheory/Beal/PrimeEstimate/Laplace.lean, Apache License 2.0.
The signed form handles the coefficients of a real Dirichlet character.
-/
import PrimeCharacter
import OAI.NumberTheory.Beal.PrimeEstimate.Right
import Mathlib.Analysis.Calculus.ParametricIntegral

namespace Erdos364.Relative.AP12
noncomputable section
open MeasureTheory Complex Set Filter Asymptotics OAI.NumberTheory.Beal.PrimeEstimate

variable {s : ℂ} {f : ℝ → ℝ} {C : ℝ}

lemma signed_lap (c : ℕ → ℝ) (hf : Growth f 1 C)
    (he : ∀ x, f x = ∑ k ∈ Finset.Icc 1 ⌊Real.exp x⌋₊, c k) (hs : 1 < s.re)
    (hc : LSeriesSummable (fun n => (c n : ℂ)) s) :
    LSeries (fun n => (c n : ℂ)) s = s * lap f s := by
  have hi : Real.exp '' Ioi 0 = Ioi 1 := by
    ext t
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact Real.one_lt_exp_iff.mpr hx
    · intro (ht : 1 < t)
      exact ⟨Real.log t,Real.log_pos ht,Real.exp_log (by linarith)⟩
  rw [LSeries_eq_mul_integral _ zero_le_one hs hc, ← hi,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn]
  · congr 1
    unfold lap
    refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
    rw [abs_of_pos (Real.exp_pos _),real_smul,he,ofReal_sum,mul_left_comm,
      cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos x).ne'),
      ← ofReal_log (Real.exp_pos x).le,Real.log_exp,ofReal_exp,← exp_add]
    rw [show (x : ℂ) + (x : ℂ)* -(s+1) = -s*x by ring]
  · refine isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h := hf.bound _ (Real.log_nonneg hn')
    rw [he,one_mul,Real.exp_log (by linarith),Nat.floor_natCast] at h
    simpa [← ofReal_sum,Real.norm_eq_abs] using h

def prefixSum (x : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊Real.exp x⌋₊, sign n

lemma growth_prefix : Growth prefixSum 0 1 := by
  constructor
  · exact (measurable_of_countable
      (fun m : ℕ => ∑ n ∈ Finset.Icc 1 m, sign n)).comp (by fun_prop : Measurable
        (fun x : ℝ => ⌊Real.exp x⌋₊))
  · intro x _
    rw [zero_mul,Real.exp_zero,one_mul]
    exact partial_bound _

def L (s : ℂ) : ℂ := s * lap prefixSum s

lemma L_eq (hs : 1 < s.re) : L s = LSeries (fun n : ℕ => chi n) s := by
  have hg : Growth prefixSum 1 1 := by
    refine ⟨growth_prefix.meas,?_⟩
    intro x hx
    exact (partial_bound _).trans (by rw [one_mul,one_mul]; exact Real.one_le_exp hx)
  have h := chi.LSeriesSummable_of_one_lt_re hs
  have hfun : (fun n : ℕ => chi n) = (fun n => (sign n:ℂ)) := funext chi_eq
  rw [hfun]
  exact (signed_lap sign hg (fun _ => rfl) hs (hfun ▸ h)).symm

lemma L_diff (hs : 0 < s.re) : DifferentiableAt ℂ L s :=
  differentiableAt_id.mul (growth_prefix.differentiable hs)

lemma L_bound (hs : 1/2 ≤ s.re) : ‖L s‖ ≤ ‖s‖*2 := by
  rw [L,norm_mul]
  exact mul_le_mul_of_nonneg_left
    ((growth_prefix.norm_lap (by linarith : 0 < s.re)).trans
      ((div_le_iff₀ (by linarith)).mpr (by linarith))) (norm_nonneg _)

lemma L_ne (hs : 1 < s.re) : L s ≠ 0 := by
  rw [L_eq hs]
  exact chi.LSeries_ne_zero_of_one_lt_re hs

end
end Erdos364.Relative.AP12
