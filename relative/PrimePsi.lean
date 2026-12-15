import PrimeRight

namespace Erdos364.Relative.AP12
open Real ArithmeticFunction Chebyshev Finset MeasureTheory
open OAI.NumberTheory.Beal.PrimeEstimate
noncomputable section

def twistedPsi (x : ℝ) : ℝ := ∑ k ∈ Icc 1 ⌊exp x⌋₊, coeff k

lemma ordinary_eq (x : ℝ) : ψ (exp x) = ∑ k ∈ Icc 1 ⌊exp x⌋₊, Λ k := by
  rw [psi,← Finset.Icc_succ_left_eq_Ioc]; rfl

lemma twisted_bound (x : ℝ) : |twistedPsi x| ≤ ψ (exp x) := by
  rw [twistedPsi,ordinary_eq]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => coeff_bound n)

lemma twist_mono : Monotone (fun x : ℝ => ψ (exp x) + twistedPsi x) := by
  intro x y hxy
  simp only [ordinary_eq,twistedPsi,← sum_add_distrib]
  apply sum_le_sum_of_subset_of_nonneg
  · exact Finset.Icc_subset_Icc le_rfl (Nat.floor_mono (exp_le_exp.mpr hxy))
  · intro n _ _
    linarith [(abs_le.mp (coeff_bound n)).1]

lemma twisted_integrable (a b : ℝ) : IntervalIntegrable twistedPsi volume a b := by
  have h := (twist_mono.intervalIntegrable (a:=a) (b:=b) (μ:=volume)).sub
    ((psi_mono.comp Real.exp_monotone).intervalIntegrable)
  simpa only [Pi.sub_def,Function.comp_def,add_sub_cancel_left] using h

lemma twisted_growth : Growth twistedPsi 1 (Real.log 4 + 4) := by
  refine ⟨(measurable_of_countable
      (fun m : ℕ => ∑ n ∈ Finset.Icc 1 m, coeff n)).comp (by fun_prop : Measurable
        (fun x : ℝ => ⌊exp x⌋₊)),?_⟩
  intro x _
  rw [one_mul]
  exact (twisted_bound x).trans (psi_le_const_mul_self (exp_pos x).le)

lemma T_lap {s : ℂ} (hs : 1 < s.re) : T s = s * lap twistedPsi s := by
  rw [T_eq hs]
  exact signed_lap coeff twisted_growth (fun _ => rfl) hs (coeff_sum hs)

end
end Erdos364.Relative.AP12
