/-
Adapted from OpenAI math d8a83e95 under Apache 2.0.
OAI/NumberTheory/Beal/Calibration modules: TaperReserve TaperThermal Taper.
Modified for a quadratic base and uniform packet widths.
-/
import FlatInput
import CalHarvest
import OAI.NumberTheory.Beal.Calibration.TaperCollect
import OAI.NumberTheory.Beal.ProbeCalculus.ResidueBound
import CalPrimed
import OAI.NumberTheory.Beal.WindowPrice.Standard
import CalClose
import OAI.NumberTheory.Beal.WindowPrice.System
import OAI.NumberTheory.Beal.Profile.Rules
import OAI.NumberTheory.Beal.JetBounds.JetLaws
import CalFee
import OAI.NumberTheory.Beal.Rate.Tactic

open Erdos364.Relative (absAut)
open OAI.NumberTheory.Beal.Calibration.Taper

/- TaperReserve.lean -/
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.RelativeCalibration.Taper

open NumberField Filter OAI.NumberTheory.Transcendence.Arith Spectral

variable {K : Type} [Field K] [NumberField K] {R : Type} [Field R] [NumberField R] [Algebra R K]

open ProbeCalculus Cone WindowPrice
open scoped BigOperators

variable {s : Erdos364.Relative.Input R K} {q : ℕ} {A : Type} [Fintype A]
  (S : State s q A)
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {H : ℝ} {N : ℕ} [NeZero N]
  (J : L.TaperPack S.P.angle S.band H N)

private theorem read_ask {m : ℕ} {f : S.P.Assign → 𝓞 K} :
    (S.ask f H m).read L = Read.tapMod S.P.angle.cut H m f := by
  rw [State.ask, Test.read_tap]
  rfl

variable {y : Fin 2} {U t : ℝ}
include J

/-- After the move taps and taper requests, buying the reserve costs at
most nominal capacity minus the rebate. -/
theorem reserve_ub [IsGalois R K]
    (h : 0 < H) (hv : Aux s v y) (hδ : (v.resPrime.val : 𝓞 K) ∣ S.P.stage.δ)
    (hd : ∀ x i, S.d x + (Act.pure s U t).h i ∈ Set.Icc 0 H) :
    let a := Act.pure s U t
    ((S.reserve a N H).read L).UB ((S.taps a).read L ⊔ tint S L H)
      (Asymptotic.const L.U (S.denom * S.resCost a N H -
        ∑ j : A × Fin q, S.P.angle.ω *
          rebate S.P.angle S.band (Module.finrank R K) H (S.d j.1 + t) j.2)) := by
  intro a
  rw [S.reserve_eq, S.denom_mul_resCost, ← Finset.sum_sub_distrib]
  simp only [Test.read_sum]
  refine collect fun j => ?_
  let f (i) (z) := S.resp a j z i
  let c := S.P.angle.cut
  have cm : S.P.angle.ω = c.J.mass := S.P.angle.mass_mid.symm
  have ft (i) : S.P.env.Typed c.I (f i) := S.P.typed _
  let d i := S.d j.1 + a.h i
  have free (i) : Read.tapMod c (d i) N (f i) ≤ (S.taps a).read L ⊔ tint S L H := by
    refine le_sup_of_le_left (Read.le_iff.mpr fun W z hz => ?_)
    exact World.sees_tapMod_of (ft i) hz.assigns
      (((State.sees_taps.mp hz).2 j i).dvd (dvd_zero _))
  have dh (i) : d i ≤ H := (hd _ _).2
  let k := endpoint s y
  refine last_rebate k ?_ ?_
  · intro i
    rw [read_ask, cm, ← mul_assoc]
    exact (Read.tapMod_grow (ft i) (dh i) (NeZero.ne N)).mono le_rfl (free i)
  intro Z hR hothers
  let Q := crop (R:=R) J j.2 (d k)
  have qfree : (Q.focus c.I 0).read (fun _ z => modO N (f k z)) ≤ Z := by
    refine Read.le_iff.mpr fun W z hz => ?_
    rw [World.sees_read (by exact .of_forall fun _ => (ft k).post (modO N))]
    refine ⟨hz.assigns, ?_⟩
    obtain ⟨ht,hr⟩ := World.sees_sup.mp (hz.mono hR)
    exact harvest S J h hδ hr j hv ((State.sees_taps.mp ht).2 j k)
      (fun i hi => (State.sees_ask.mp (hz.mono (hothers i hi))).2)
  rw [read_ask, map_sub]
  refine ((Read.tapMod_upgrade_probe (Q := Q) (ft k) (dh k) (NeZero.ne N) dvd_rfl
    (crop_ge (R:=R) J _ _) (crop_le (R:=R) J h _ (dh k))).mono le_rfl
      (sup_le ((free k).trans hR) qfree)).weaken (sub_le_sub ?_ ?_)
  · rw [cm, mul_assoc]
  · exact rebate_le (R:=R) J h _ (hd j.1 k).1

end OAI.NumberTheory.Beal.RelativeCalibration.Taper
end

/- TaperThermal.lean -/
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.RelativeCalibration.Taper

open NumberField Filter OAI.NumberTheory.Transcendence.Arith Spectral

variable {K : Type} [Field K] [NumberField K] {R : Type} [Field R] [NumberField R] [Algebra R K]

open ProbeCalculus Cone WindowPrice
open scoped BigOperators

variable {s : Erdos364.Relative.Input R K} {q : ℕ} {A : Type} [Fintype A]
  (S : State s q A)
  {v : FinPlace K}
  {H : ℝ}

/-- Total normalized rebate minus charge, conservatively. -/
def gain (H t : ℝ) : ℝ :=
  2 * Module.finrank R K * s.window.len * (S.top - (𝔼 x, S.d x) - t) -
    waste S.P.angle s.window (Module.finrank R K) H S.top q

variable [Nonempty A]

private theorem total (h : 0 < H) (hq : 0 < q) (hm : 0 ≤ S.top) (t : ℝ) :
    (∑ j : A × Fin q, S.P.angle.ω *
      charge S.P.angle S.band (Module.finrank R K) H S.top j.2) -
    (∑ j : A × Fin q, S.P.angle.ω *
      rebate S.P.angle S.band (Module.finrank R K) H (S.d j.1 + t) j.2)
    ≤ S.denom * (- gain S H t) := by
  let e : ℝ := Module.finrank R K
  have eq : - gain S H t = 𝔼 x,
      (waste S.P.angle S.band e H S.top q - 2 * e * S.band.len * (S.top - (S.d x + t))) := by
    rw [gain, Finset.expect_sub_distrib, ← Finset.mul_expect, Finset.expect_sub_distrib,
      Finset.expect_add_distrib]
    simp only [waste, State.band, Band.len_scale, e, Finset.expect_const Finset.univ_nonempty]
    rw [neg_sub, sub_sub]
  rw [eq, ← S.sum_eq_denom, ← Finset.sum_sub_distrib, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun x _ => ?_
  simp only [← mul_sub, ← Finset.mul_sum]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (ramp_account S.P.angle S.band h hq hm (Nat.cast_nonneg _) (S.d x + t))
    S.P.angle.omega_pos.le

variable [IsGalois R K] [IsGalois ℚ K] [JetAPI K] {y : Fin 2} {U t : ℝ}

omit [Fintype A] [Nonempty A] in
private theorem pack (L : ScaledModel v (H * S.κ)) (h : 0 < H) (hv : Aux s v y)
    {N : ℕ} [NeZero N] (hN : v.resPrime.val ^ 2 ∣ N) :
    Nonempty (L.TaperPack S.P.angle S.band H N) := by
  have hk := mul_pos h S.κ_pos
  refine JetAPI.taper L hk hv.unram S.P.angle S.band ?_ H h ?_ N hN
  · rw [State.band, Band.hi_scale, Band.lo_scale, mul_left_comm (v.resPrime.val : ℝ)]
    exact mul_le_mul_of_nonneg_left hv.simple S.κ_pos.le
  · rw [State.band, Band.hi_scale, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hv.large hk.le

theorem thermal (L : ScaledModel v (H * S.κ)) [L.WindowLaws]
    (h : 0 < H) (hq : 0 < q) (hm : 0 ≤ S.top) (hv : Aux s v y)
    (hδ : (v.resPrime.val : 𝓞 K) ∣ S.P.stage.δ)
    {N : ℕ} [NeZero N] (hN : v.resPrime.val ^ 2 ∣ N)
    (hd : ∀ x i, S.d x + (Act.pure s U t).h i ∈ Set.Icc 0 H) :
    let a := Act.pure s U t
    L.testPrice.cost (S.oldMarks + S.taps a + S.reserve a N H) ≤
      L.testPrice.cost (S.marks + S.taps a) + S.denom * (S.resCost a N H - gain S H t) := by
  intro a
  apply L.testPrice_le_of_ub
  obtain ⟨J⟩ := pack S L h hv hN
  let R := (S.oldMarks + S.taps a).read L
  rw [Test.read_add]
  refine ((Read.UB.trans (reserve_ub S J h hv hδ hd)
    ((tint_ub S L H).sup_left _)).sup_left R |>.mono le_rfl ?_).weaken ?_
  · simp only [State.marks, Test.read_add, R]
    exact sup_le
      (sup_le (le_sup_left.trans le_sup_left) le_sup_right)
      (sup_le le_sup_right (le_sup_right.trans le_sup_left))
  · rw [← map_add, Asymptotic.const_le, sub_add, mul_sub]
    linear_combination total S h hq hm t

end OAI.NumberTheory.Beal.RelativeCalibration.Taper
end

/- Taper.lean -/
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.RelativeCalibration
open NumberField Filter OAI.NumberTheory.Transcendence.Arith Spectral WindowPrice
open scoped BigOperators

variable {K : Type} [Field K] [NumberField K] {R : Type} [Field R] [NumberField R] [Algebra R K] [IsGalois R K] [IsGalois ℚ K] [Profiles] [JetAPI K]
  (O : WindowPrice.System K)

namespace Taper

variable {s : Erdos364.Relative.Input R K} {q : ℕ} {A : Type} [Fintype A] [Nonempty A]
    (S : State s q A)
    {v : FinPlace K} {y : Fin 2} {U t H : ℝ}

private theorem cold (h : 0 < H) (hq : 0 < q) (hm : 0 ≤ S.top) (hv : Aux s v y)
    (hδ : (v.resPrime.val : 𝓞 K) ∣ S.P.stage.δ)
    {N : ℕ} [NeZero N] (hN : v.resPrime.val ^ 2 ∣ N)
    (hd : ∀ x i, S.d x + (Act.pure s U t).h i ∈ Set.Icc 0 H) :
    let a := Act.pure s U t
    O.C.cost (S.oldMarks + S.taps a + S.reserve a N H) / S.denom ≤
      O.C.cost (S.marks + S.taps a) / S.denom
      + (S.resCost a N H - gain S H t)
      + H / v.place.weight * (S.κ * S.oldMarks.fee / S.denom) := by
  intro a
  let W := O.W v (H * S.κ)
  have hk := mul_pos h S.κ_pos
  let R := S.oldMarks + S.taps a + S.reserve a N H
  let M := S.marks + S.taps a
  have hR : R.Pure := (Test.all_add ..).mpr
    ⟨(Test.all_add ..).mpr ⟨S.oldMarks_pure, (S.taps_taps a).pure⟩,
      (S.reserve_taps a N H).pure⟩
  have hM : M.Pure := (Test.all_add ..).mpr ⟨S.marks_pure, (S.taps_taps a).pure⟩
  have hf : R.fee = S.oldMarks.fee := by
    simp only [R, map_add, (S.taps_taps a).fee, (S.reserve_taps a N H).fee, add_zero]
  have hw : W.cost R ≤ W.cost M + S.denom * (S.resCost a N H - gain S H t) := by
    unfold W
    transfer_price (O.W_transfer v hk)
    intro L
    exact thermal S L h hq hm hv hδ hN hd
  have hp := O.pf_single v hk hR
  rw [hf] at hp
  have p := S.denom_pos hq
  rw [div_le_iff₀ p, add_mul, add_mul, div_mul_cancel₀ _ p.ne',
    mul_assoc (H / _), div_mul_cancel₀ _ p.ne']
  linear_combination hp + hw + O.dom v hk hM

end Taper

open Taper

theorem taper (s : Erdos364.Relative.Input R K) : Taper s O.C.cost := by
  obtain ⟨v, y, hv⟩ := exists_aux s
  refine ⟨v.resPrime.val, v.resPrime.property.ne_zero, ?_⟩
  filter_upwards [State.eventually_old_fee s, Rate.small v.place.weight_pos,
    Rate.big_n (Module.finrank R K), Rate.big_r s.window.len]
    with g hold hw he hlen D hD hp q A _ _ S ε U t hε hr hδ ht htU hU
  intro a H
  have : NeZero (D^2) := ⟨pow_ne_zero _ hD⟩
  have hpδ : (v.resPrime.val : 𝓞 K) ∣ S.P.stage.δ := by
    obtain ⟨n,hn⟩ := hδ
    exact hv.radical n _ ((Nat.cast_dvd_cast hp).trans hn)
  have hd (x : A) (i) : S.d x + a.h i ∈ Set.Icc 0 H := by
    have hi : a.h i ∈ Set.Icc 0 (g.r 12000) := by
      rcases i with (i|i)|i
      · exact ⟨ht.trans htU, hU⟩
      · exact ⟨ht, htU.trans hU⟩
      · exact ⟨le_rfl,(g.r_pos _).le⟩
    constructor <;> rates [hr.d_bounds x]
  have err : waste S.P.angle s.window (Module.finrank R K) H S.top q
      + H / v.place.weight * (S.κ * S.oldMarks.fee / S.denom)
      ≤ g.r (-10000) := by
    unfold waste
    rates [hr.top, hr.q_lo, hr.eta, hold S hr hε]
  have est := cold O S (g.r_pos 500000) hr.q_pos hr.top_pos.le hv hpδ
    (pow_dvd_pow_of_dvd hp 2) hd
  dsimp only [gain] at est
  linear_combination est + err

end OAI.NumberTheory.Beal.RelativeCalibration
end
