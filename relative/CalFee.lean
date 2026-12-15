/-
Adapted from OpenAI math d8a83e95 under Apache 2.0.
OAI/NumberTheory/Beal/Calibration modules: MarkerBounds Fee.
Modified for a quadratic base and uniform packet widths.
-/
import FlatInput
import CalState
import OAI.NumberTheory.Beal.Calibration.MarkerBounds
import OAI.NumberTheory.Beal.Rate.Tactic

open Erdos364.Relative (absAut)

/- MarkerBounds.lean -/
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal
open WindowPrice Spectral
open Real NumberField
open scoped Classical BigOperators

namespace RelativeCalibration.State.Regular

variable {K : Type} [Field K] [NumberField K] {R : Type} [Field R] [NumberField R] [Algebra R K] {s : Erdos364.Relative.Input R K} {q : ℕ} {A : Type}
  [Fintype A] {S : State s q A} {g : Rate} {ε : ℝ}
  (hr : S.Regular g ε)
include hr

private theorem fee_marker (i : A × Letter s.m) (z : Slot K) (hlen : z.band.len = s.window.len) :
    S.κ * (S.P.marker i z S.top).fee ≤
      S.P.angle.ω * q *
        (2 * (S.κ * (S.P.angle.leaf z.band).width) *
          ((S.P.leaf i).width + (OAI.NumberTheory.ABC.logRootDiscriminant K / 2 + theta s.window + ε))) := by
  let D := S.P.angle.leaf z.band
  have hpsi : psi (D.lo / D.hi) ≤ psi (s.window.lo / s.window.hi) :=
    psi_le_of_len (hlen.ge.trans (S.P.angle.leaf_len_ge z.band))
  rw [theta_eq_psi]
  have hk := S.κ_pos
  have hw := S.P.angle.omega_pos
  have hd := D.width_pos
  refine (mul_le_mul_of_nonneg_left (S.P.fee_marker_le i z S.top (hr.shaped i)) hk.le).trans ?_
  linear_combination (S.κ * 2 * S.P.angle.ω * q * D.width) * hpsi

variable [Nonempty A]

theorem fee_old_le :
    S.κ * S.oldMarks.fee / S.denom ≤
      S.h * (Fintype.card (Letter s.m) *
        (2 * (3 / exp (g.r 49000)) *
          max 0 (g.r 510000 + (OAI.NumberTheory.ABC.logRootDiscriminant K / 2 + theta s.window + ε)))) := by
  rw [div_le_iff₀' hr.denom_pos, h, Finset.expect_mul, ← S.sum_eq_denom, S.oldMarks_eq_sum]
  let M := max 0 (g.r 510000 + (OAI.NumberTheory.ABC.logRootDiscriminant K / 2 + theta s.window + ε))
  let c := 2 * (3 / exp (g.r 49000)) * M
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  calc
    _ ≤ ∑ _ : S.old x, ∑ _ : Letter s.m, S.P.angle.ω * q * c := by
      refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun i _ =>
        (hr.fee_marker (x,i) z (hr.len x z Multiset.coe_mem)).trans ?_
      have hw := S.P.angle.omega_pos
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hk := S.κ_pos
      have hd := (S.P.angle.leaf z.1.band).width_pos
      apply mul_le_mul_of_nonneg _ _ (by positivity) (le_max_left ..)
      · apply mul_le_mul_of_nonneg_left _ (by norm_num)
        refine (mul_le_mul_of_nonneg_left (S.P.angle.leaf_width_crude _) hk.le).trans ?_
        rw [← mul_div_assoc, mul_comm S.κ, ← div_div_eq_mul_div]
        exact div_le_div_of_nonneg_left (by norm_num) (exp_pos _)
          (hr.freq x z Multiset.coe_mem).1
      · exact le_max_of_le_right (add_le_add (hr.width_le _) le_rfl)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Multiset.card_coe, nsmul_eq_mul]
      rw [mul_left_comm _ (S.P.angle.ω * _), mul_left_comm _ (S.P.angle.ω * _)]

theorem fee_new_le [IsGalois R K] :
    S.κ * S.newMarks.fee / S.denom ≤
      Module.finrank R K *
        (2 * (S.P.angle.leaf s.window).width *
          (S.width + (OAI.NumberTheory.ABC.logRootDiscriminant K / 2 + theta s.window + ε))) := by
  set C := OAI.NumberTheory.ABC.logRootDiscriminant K / 2 + theta s.window + ε
  rw [div_le_iff₀' hr.denom_pos, width,
    ← Finset.expect_const (s := (Finset.univ : Finset A)) Finset.univ_nonempty C,
    ← Finset.expect_add_distrib, Finset.mul_expect, Finset.mul_expect,
    ← S.sum_eq_denom, S.newMarks_eq_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [mul_left_comm (S.P.angle.ω * _), ← IsGalois.card_aut_eq_finrank,
    Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun τ _ => (hr.fee_marker _ _ (s.window.len_scale _ S.κ_pos)).trans ?_
  rw [hr.width_flat x _ (.inr 0)]
  dsimp only
  rw [band, S.P.angle.leaf_scale, Band.width_scale, mul_div_cancel₀ _ S.κ_pos.ne']

end RelativeCalibration.State.Regular
end OAI.NumberTheory.Beal
end

/- Fee.lean -/
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.RelativeCalibration.State

open WindowPrice Spectral
open Real NumberField Filter

variable {K : Type} [Field K] [NumberField K] {R : Type} [Field R] [NumberField R] [Algebra R K] (s : Erdos364.Relative.Input R K)

theorem eventually_old_fee :
    ∀ᶠ g : Rate in atTop, ∀ {q : ℕ} {A : Type} [Fintype A] [Nonempty A]
      (S : State s q A) {ε : ℝ}, S.Regular g ε → ε ≤ 1 →
        S.κ * S.oldMarks.fee / S.denom ≤ g.r (-10000000) := by
  filter_upwards [Rate.big_n (Fintype.card (Letter s.m)),
    Rate.big_r (OAI.NumberTheory.ABC.logRootDiscriminant K), Rate.big_r (theta s.window)] with
    g hcard hdisc htheta q A _ _ S ε hr hε
  refine hr.fee_old_le.trans ?_
  rates [S.h_nonneg, hr.h_le]

theorem eventually_fee [IsGalois R K] :
    ∀ᶠ g : Rate in atTop, ∀ {q : ℕ} {A : Type} [Fintype A] [Nonempty A]
      (S : State s q A) {ε : ℝ}, S.Regular g ε → ε ≤ 1 →
        S.κ * S.marks.fee / S.denom ≤
          4 * Module.finrank R K * s.window.width *
            (S.width + (OAI.NumberTheory.ABC.logRootDiscriminant K / 2 + theta s.window + ε)) +
            g.r (-9000000) := by
  filter_upwards [eventually_old_fee s, Rate.big_n (Module.finrank R K),
    Rate.small s.window.pos, Rate.big_r (OAI.NumberTheory.ABC.logRootDiscriminant K), Rate.big_r (theta s.window)] with
    g hold hrank hlo hdisc htheta q A _ _ S ε hr hε
  rw [marks, map_add, mul_add, add_div]
  refine (add_le_add (hold S hr hε) hr.fee_new_le).trans ?_
  have err : g.r (-10000000) +
      Module.finrank R K *
        (2 * ((S.P.angle.leaf s.window).width - 2 * s.window.width) *
          (S.width + (OAI.NumberTheory.ABC.logRootDiscriminant K / 2 + theta s.window + ε))) ≤
      g.r (-9000000) := by
    rates [S.P.angle.leaf_width_sub s.window, hr.eta, hr.avg_width_le]
  linear_combination err

end OAI.NumberTheory.Beal.RelativeCalibration.State
end
