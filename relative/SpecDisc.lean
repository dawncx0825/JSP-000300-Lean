/-
Adapted from OpenAI math d8a83e95 under Apache 2.0.
OAI/NumberTheory/Beal/SpectralBound modules: Discriminant.
Modified for a quadratic base and uniform packet widths.
-/
import SpecScene
import OAI.NumberTheory.Beal.Spectral.Basic
import OAI.NumberTheory.Beal.WeightedSum

open Erdos364.Relative (absAut)

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.RelativeBound

open WindowPrice Spectral RelativeCalibration Weighted
open NumberField Real OAI.NumberTheory.Transcendence.Arith Filter

variable {K : Type} [Field K] [NumberField K] {R : Type} [Field R] [NumberField R] [Algebra R K] {s : Erdos364.Relative.Input R K}

lemma degree_twice (s : Erdos364.Relative.Input R K) :
    (Module.finrank ℚ K : ℝ) = 2 * Module.finrank R K := by
  rw [← Module.finrank_mul_finrank ℚ R K, s.hF]
  norm_num

theorem exists_covers (s : Erdos364.Relative.Input R K) : ∃ small, Covers s small := by
  let P (v : FinPlace K) := (s.flag v).Null ∧ s.δ v = 0 ∧ v.abv (discr K) = 1 ∧ v.abv 12 = 1
  have hd : (discr K : K) ≠ 0 := by exact_mod_cast discr_ne_zero K
  have he : ∀ᶠ v in cofinite, P v :=
    (eventually_cofinite.mpr s.finite).and
      ((eventually_cofinite.mpr (finite_delta (fun i => (s.x i : K)))).and
      ((Place.eventually_iff_fin.mp (Place.eventually_one hd)).and
       (Place.eventually_iff_fin.mp (Place.eventually_one (by norm_num : (12:K) ≠ 0)))))
  let small := (eventually_cofinite.mp he).toFinset
  have h (v : FinPlace K) : v ∉ small → P v := by simp [small]
  exact ⟨small, fun v hv => (h v hv).1, fun v hv => (h v hv).2.1, fun v hv => (h v hv).2.2.1, fun v hv => (h v hv).2.2.2⟩

theorem Scene.t_pos (z : Scene s) : 0 < z.t := s.window.width_pos.trans z.width_lt

theorem Scene.U_pos (z : Scene s) : 0 < z.U := z.t_pos.trans z.t_lt

variable {z : Scene s} {q : ℕ} {A : Type} {S : State s q A} {m : ℕ} {H : ℝ}

theorem Ready.top_pos (h : Ready z S m H) : 0 < S.top := z.low_pos.trans_le h.low_le

theorem Ready.denom_pos [Fintype A] [Nonempty A] (h : Ready z S m H) : 0 < S.denom :=
  S.denom_pos h.q_pos

variable (s)

/-- Local contribution to target spectral inequality. -/
def summand (v : FinPlace K) : ℝ :=
  (s.flag v).psi + 2 * s.window.width * s.δ v - 2 * (s.flag v).w * s.flatS v

/-- Charged contribution. -/
def charge (v : FinPlace K) : ℝ :=
  Module.finrank R K * summand s v -
    s.window.width * (log (v.abv (discr K)) - Module.finrank R K * log (v.abv 12))

def targetL : ℝ :=
  Module.finrank R K * wsum (summand s) -
    s.window.width * (-(Module.finrank ℚ K * OAI.NumberTheory.ABC.logRootDiscriminant K) -
      Module.finrank R K * (-log 12))

def targetR : ℝ :=
  Module.finrank R K * (s.window.width * (s.flatJ + s.window.len + 4 * theta s.window)) +
    2 * s.window.width * (Module.finrank R K * OAI.NumberTheory.ABC.logRootDiscriminant K)

theorem flat_of_target (h : targetL s ≤ targetR s) : s.FlatBound := by
  have hk : (0:ℝ) < Module.finrank R K := Nat.cast_pos.mpr Module.finrank_pos
  have hθ : theta s.window ≤ Erdos364.Score.theta := Erdos364.Relative.theta_lt.le
  change wsum (summand s) ≤ _
  apply le_of_mul_le_mul_left _ hk
  unfold targetL targetR at h
  rw [degree_twice s] at h
  have hw := s.window.width_pos
  linear_combination h + (4 * (Module.finrank R K : ℝ) * s.window.width) * hθ

variable {s}

private theorem total_disc (K : Type) [Field K] [NumberField K] :
    Total (fun v : FinPlace K => log (v.abv (discr K)))
      (-(Module.finrank ℚ K * OAI.NumberTheory.ABC.logRootDiscriminant K)) := by
  rw [OAI.NumberTheory.ABC.logRootDiscriminant, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')]
  simpa using total_log (discr K : K)

private theorem total_twelve (K : Type) [Field K] [NumberField K] :
    Total (fun v : FinPlace K => log (v.abv 12)) (-log 12) := by
  have h := total_log (12:K)
  have hh (σ : K →+* ℂ) : ‖σ 12‖ = 12 := by
    rw [map_ofNat]
    norm_num
  simp_rw [hh] at h
  rw [Finset.expect_const Finset.univ_nonempty] at h
  exact h

theorem Scene.sum_charge (z : Scene s) :
    ∑ v ∈ z.small, v.place.weight * charge s v = targetL s := by
  have hs (v) (hv : v ∉ z.small) : summand s v = 0 := by
    have hf := z.covers.flag v hv
    have hz : (s.flag v).psi = 0 := Flag.Null.psi_eq_zero (F:=(s.flag v).scalar) hf s.window
    simp [summand, hz, hf.1, z.covers.delta v hv]
  have ht : Total (summand s) (wsum (summand s)) :=
    total_wsum' (z.small.finite_toSet.eventually_cofinite_notMem.mono fun v hv => hs v hv)
  have hc : Total (charge s) (targetL s) := by
    exact (ht.mul (Module.finrank R K)).sub
      (((total_disc K).sub ((total_twelve K).mul (Module.finrank R K))).mul s.window.width)
  exact (hc.eq_sum z.small (fun v hv => by
    simp [charge, hs v hv, z.covers.disc v hv, z.covers.baseDisc v hv])).symm

end OAI.NumberTheory.Beal.RelativeBound
end
