/-
Adapted from OpenAI math d8a83e95,
OAI/NumberTheory/Beal/PrimeEstimate/Right.lean, Apache License 2.0.
-/
import PrimeRight

namespace Erdos364.Relative.AP12
open Complex ArithmeticFunction OAI.NumberTheory.Beal.PrimeEstimate

/-- The mixed 3-4-1 inequality. Only the middle term needs twisting. -/
lemma mixed_pos {σ : ℝ} (hs : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (W ⟨σ,0⟩).re + 4 * (T ⟨σ,t⟩).re + (W ⟨σ,2*t⟩).re := by
  let f (n : ℕ) := (Λ n : ℂ)
  let g (n : ℕ) := (coeff n : ℂ)
  have h (u : ℝ) : HasSum (fun n => (LSeries.term f ⟨σ,u⟩ n).re) (W ⟨σ,u⟩).re :=
    reCLM.hasSum (show Summable (LSeries.term f ⟨σ,u⟩) from
      LSeriesSummable_vonMangoldt hs).hasSum
  have h' : HasSum (fun n => (LSeries.term g ⟨σ,t⟩ n).re) (T ⟨σ,t⟩).re := by
    rw [T_eq (show 1 < (⟨σ,t⟩:ℂ).re from hs)]
    exact reCLM.hasSum (show Summable (LSeries.term g ⟨σ,t⟩) from coeff_sum hs).hasSum
  rw [← ((((h 0).mul_left 3).add (h'.mul_left 4)).add (h (2*t))).tsum_eq]
  apply tsum_nonneg
  intro n
  simp only [f,g,term_re,mul_zero,Real.cos_zero,mul_one]
  split
  · norm_num
  · rw [mul_left_comm _ 2,Real.cos_two_mul,coeff]
    have hnn : 0 ≤ Λ n / (n : ℝ)^σ :=
      div_nonneg vonMangoldt_nonneg (by positivity)
    have hs' : 0 ≤ 1-(sign n)^2 := by
      rcases sign_cases n with h|h|h <;> rw [h] <;> norm_num
    exact (show 0 ≤ Λ n / (n : ℝ)^σ *
      (2 * ((sign n + Real.cos (Real.log n*t))^2 + (1-(sign n)^2))) from
      mul_nonneg hnn (by positivity)).trans (by apply le_of_eq; ring)

end Erdos364.Relative.AP12
