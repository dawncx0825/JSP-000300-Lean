/-
The scaling of the contour parameter follows OpenAI math d8a83e95,
OAI/NumberTheory/Beal/PrimeEstimate/Desmooth.lean, Apache License 2.0.
-/
import PrimeDesmooth
import PrimeTheta

namespace Erdos364.Relative.AP12
open Real Filter Chebyshev OAI.NumberTheory.Beal.PrimeEstimate
open scoped Classical
noncomputable section

lemma doubled_estimate {L x : ℝ} (h : Large L) (hs : Safe L) (hx : x = 10^12 * L^2)
    (S : Nat.Primes → Prop) (a : ℝ)
    (ha : (S = split12 ∧ a = 1) ∨ (S = inert12 ∧ a = -1)) :
    |doubled S x - exp x| ≤ exp (x-L) := by
  have hL := h.one
  have he : √(exp x) = exp (x/2) := by
    rw [sqrt_eq_rpow,rpow_def_of_pos (exp_pos x),log_exp]
    ring_nf
  have hz := abs_psi_sub_theta_le_sqrt_mul_log
    (one_le_exp (show 0 ≤ x by rw [hx]; positivity))
  rw [he,log_exp,mul_right_comm] at hz
  have hz' : |ψ (exp x) - θ (exp x)| ≤ exp (x-2*L) := by
    apply (hz.trans (mul_le_mul_of_nonneg_right
      (show 2*x ≤ exp L by nlinarith [h.big]) (exp_pos _).le)).trans
    rw [← exp_add,exp_le_exp]
    nlinarith
  have hψ := ordinary_psi h hx
  unfold OAI.NumberTheory.Beal.PrimeEstimate.error at hψ
  have hc := compare_sums x S a ha
  rw [th_real] at hc
  have h0 : 1 ≤ exp (x-2*L) := one_le_exp (by nlinarith)
  have hh : |twistedTheta x| ≤ 9 * exp (x-2*L) := by
    have h1 := abs_le.mp (twist_estimate h hs hx)
    have h2 := abs_le.mp ((remove_powers x).trans (le_of_abs_le hz'))
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have h3 : |a * twistedTheta x| ≤ 9 * exp (x-2*L) := by
    rcases ha with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simpa using hh
  calc
    _ ≤ 16 * exp (x-2*L) := by
      have h4 := abs_le.mp hc
      have h5 := abs_le.mp h3
      have h6 := abs_le.mp hψ
      have h7 := abs_le.mp hz'
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    _ ≤ exp L * exp (x-2*L) := mul_le_mul_of_nonneg_right (by linarith [h.exp]) (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

theorem doubled_pnt (S : Nat.Primes → Prop) (ha : S = split12 ∨ S = inert12) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop, |doubled S x - exp x| ≤ exp (x - c * √x) := by
  have hc : (0:ℝ) < 1/10^6 := by norm_num
  have ht := tendsto_sqrt_atTop.const_mul_atTop hc
  refine ⟨_,hc,?_⟩
  filter_upwards [ht.eventually eventually_large,ht.eventually eventually_safe,
    eventually_ge_atTop 0] with x h hs hx
  have he : x = 10^12 * ((1/10^6) * √x)^2 := by rw [mul_pow,sq_sqrt hx]; ring
  rcases ha with h₁|h₂
  · exact doubled_estimate h hs he S 1 (.inl ⟨h₁,rfl⟩)
  · exact doubled_estimate h hs he S (-1) (.inr ⟨h₂,rfl⟩)

end
end Erdos364.Relative.AP12
