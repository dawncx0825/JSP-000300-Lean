/-
Adapted from OpenAI math d8a83e95 under Apache 2.0.
OAI/NumberTheory/Beal/SpectralBound modules: PrimeErrors.
Modified for a quadratic base and uniform packet widths.
-/
import SpecScene
import SpecEcho

open Erdos364.Relative (absAut)

noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.Beal.RelativeCalibration.State
open Real NumberField
open scoped BigOperators Classical
variable {K R : Type} [Field K] [NumberField K] [Field R] [NumberField R] [Algebra R K]
    {s : Erdos364.Relative.Input R K} {q : ℕ} {A : Type} [Fintype A]

theorem Regular.sum_rebate {S : State s q A} {g : Rate} {δ : ℝ}
    (hr : S.Regular g δ) {u w ε : ℝ} (hc : ∀ σ, RelativeEcho.Clear (s.classFor σ) u ε)
    (hlo : u ≤ g.r 49000 - log s.window.hi)
    (hhi : g.r 70000 - log s.window.lo + s.window.len ≤ w) :
    4 * s.window.width * (s.window.len/2 - ε) * S.h ≤
      ∑ p ∈ Echo.primes u w, S.rebate p := by
  let m := (s.window.len/2 - ε) * (2 * s.window.width)
  rw [show 4 * s.window.width * (s.window.len/2 - ε) * S.h = 2 * (S.h * m) by dsimp [m]; ring]
  simp only [rebate, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [h, Finset.expect_mul, ← Finset.expect_sum_comm]
  refine Finset.expect_le_expect fun x _ => ?_
  rw [Finset.sum_comm, ← Multiset.card_coe, ← nsmul_eq_mul,
    ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun z _ => ?_
  have hl := hr.len x z Multiset.coe_mem
  obtain ⟨ha,hb⟩ := hr.freq x z Multiset.coe_mem
  have hp := div_pos z.1.band.pos S.κ_pos
  rw [← le_log_iff_exp_le hp] at ha
  rw [← log_le_iff_le_exp hp] at hb
  dsimp only [m]
  rw [← hl]
  rw [← Finset.sum_filter]
  apply (hc _).sum_amount _ S.κ_pos
  · exact hlo.trans (sub_le_sub_right ha _)
  · rw [hl]
    exact (add_le_add (sub_le_sub_right hb _) le_rfl).trans hhi

end OAI.NumberTheory.Beal.RelativeCalibration.State
end
