/-
Adapted from OpenAI math d8a83e95,
OAI/NumberTheory/Beal/PrimeEstimate/Right.lean, Apache License 2.0.
-/
import PrimeLaplace

namespace Erdos364.Relative.AP12
noncomputable section
open Complex Filter ArithmeticFunction OAI.NumberTheory.Beal.PrimeEstimate
open scoped ArithmeticFunction.Moebius Topology
variable {s : ℂ}

lemma L_one : L 1 ≠ 0 := by
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 1) (𝓝 1) := by
    simpa using (continuous_ofReal.tendsto (1:ℝ)).mono_left
      (nhdsWithin_le_nhds (s:=Set.Ioi 1))
  have h1 := (L_diff (s:=1) (by simp)).continuousAt.tendsto.comp ht
  have h2 := (DirichletCharacter.differentiable_LFunction chi_nontrivial 1).continuousAt.tendsto.comp ht
  have he : L 1 = chi.LFunction 1 := by
    refine tendsto_nhds_unique (h1.congr' ?_) h2
    filter_upwards [self_mem_nhdsWithin] with x hx
    change L (x:ℂ) = chi.LFunction x
    have hh : 1 < (x:ℂ).re := hx
    rw [L_eq hh,chi.LFunction_eq_LSeries hh]
  rw [he]
  exact DirichletCharacter.LFunction_apply_one_ne_zero chi_nontrivial

lemma L_lower (hs : 1 < s.re) (hs₂ : s.re ≤ 2) :
    s.re - 1 ≤ 2 * ‖L s‖ := by
  let f (n : ℕ) := chi n * (μ n : ℂ)
  have hs' : 1 < (s.re : ℂ).re := hs
  have h : ‖LSeries f s‖ ≤ ‖LSeries 1 s.re‖ := by
    have e : (fun _ : ℕ => ((1 : ℝ) : ℂ)) = 1 := by ext; simp
    rw [← e]
    have hf : LSeriesSummable f s :=
      chi.LSeriesSummable_mul (LSeriesSummable_moebius_iff.mpr hs)
    refine norm_series_le _ (fun n => ?_) hf ?_
    · dsimp [f]
      rw [norm_mul]
      apply (mul_le_of_le_one_left (norm_nonneg _) (chi.norm_le_one n)).trans
      norm_cast
      exact abs_moebius_le_one
    · rw [e]
      exact LSeriesSummable_one_iff.mpr hs'
  have hpos : 0 < s.re - 1 := sub_pos.mpr hs
  have h₂ : ‖LSeries f s‖ * (s.re-1) ≤ 2 := by
    rw [← le_div_iff₀ hpos]
    apply h.trans
    rw [A_series hs',norm_mul,norm_real,Real.norm_of_nonneg (by linarith)]
    simpa [div_eq_mul_inv] using
      mul_le_mul hs₂ (growth_A.norm_lap hs') (norm_nonneg _) (by norm_num)
  have he : L s * LSeries f s = 1 := by
    rw [L_eq hs]
    exact DirichletCharacter.LSeries.mul_mu_eq_one chi hs
  calc
    _ = (‖LSeries f s‖ * (s.re-1)) * ‖L s‖ := by
      rw [mul_comm _ ‖L s‖,← mul_assoc,← norm_mul,he,norm_one,one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right h₂ (by positivity)

def coeff (n : ℕ) : ℝ := sign n * Λ n
def T (s : ℂ) := -logDeriv L s

lemma coeff_bound (n : ℕ) : |coeff n| ≤ Λ n := by
  rw [coeff,abs_mul,abs_of_nonneg vonMangoldt_nonneg]
  exact mul_le_of_le_one_left vonMangoldt_nonneg (sign_bound n)

lemma coeff_sum (hs : 1 < s.re) : LSeriesSummable (fun n => (coeff n:ℂ)) s := by
  simpa only [coeff,ofReal_mul,← chi_eq] using
    (show LSeriesSummable (fun n : ℕ => chi n * (Λ n:ℂ)) s from
      chi.LSeriesSummable_twist_vonMangoldt hs)

lemma T_eq (hs : 1 < s.re) : T s = LSeries (fun n => (coeff n:ℂ)) s := by
  have he : L =ᶠ[𝓝 s] LSeries (fun n : ℕ => chi n) :=
    Eventually.mono ((isOpen_lt continuous_const continuous_re).mem_nhds hs) (fun _ h => L_eq h)
  rw [T,logDeriv_apply,he.deriv_eq,L_eq hs,← neg_div]
  simp only [coeff,ofReal_mul,← chi_eq]
  exact (chi.LSeries_twist_vonMangoldt_eq hs).symm

lemma T_diff (hs : 0 < s.re) (hne : L s ≠ 0) : DifferentiableAt ℂ T s := by
  have hd : DifferentiableOn ℂ L {s | 0 < s.re} :=
    fun _ h => (L_diff h).differentiableWithinAt
  have ho : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const continuous_re
  exact (((hd.deriv ho).differentiableAt (ho.mem_nhds hs)).div (L_diff hs) hne).neg

lemma T_bound (hs : 1 < s.re) (hs₂ : s.re ≤ 2) : ‖T s‖ ≤ 20 / (s.re - 1) := by
  have hs' : 1 < (s.re : ℂ).re := hs
  have h : ‖T s‖ ≤ ‖W s.re‖ := by
    rw [T_eq hs]
    exact norm_series_le (fun n => Λ n) (fun n => by
      rw [norm_real,Real.norm_eq_abs]; exact coeff_bound _) (coeff_sum hs)
      (LSeriesSummable_vonMangoldt hs')
  refine (h.trans (W_bound hs')).trans ?_
  rw [ofReal_re,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by linarith)
  nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]

end
end Erdos364.Relative.AP12
