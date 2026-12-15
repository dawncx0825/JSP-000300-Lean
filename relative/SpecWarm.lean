/-
Adapted from OpenAI math d8a83e95 under Apache 2.0.
OAI/NumberTheory/Beal/SpectralBound modules: WarmComparisons.
Modified for a quadratic base and uniform packet widths.
-/
import SpecExchange
import SpecMarkers
import OAI.NumberTheory.Beal.WindowPrice.Recession

open Erdos364.Relative (absAut)

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.RelativeBound

open RelativeCalibration Spectral ProbeCalculus WindowPrice Cone Profile
open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {R : Type} [Field R] [NumberField R] [Algebra R K] {s : Erdos364.Relative.Input R K} {q : ℕ} {A : Type} [Fintype A]
variable {S : State s q A} {v : FinPlace K}
variable {z : Scene s} {m : ℕ} {H : ℝ}

private theorem slot_request (hr : Ready z S m H)
    {L : ScaledModel v S.κ} {W : World L.series}
    {x : W.Val (fun _ => S.P.Assign)}
    {r : ℝ} (hr0 : 0 < r)
    (hx : W.Sees (((S.neutralTest z.U).scale r).read L) x)
    (j : A × Fin q) (τ : Gal(K/R)) :
    ∃ slot : W.Val (fun _ => 𝓞 K),
      L.Feeds W S.P.angle.cut ⟨absAut τ,S.band⟩ (r*(S.d j.1 + z.U)) slot ∧
      W.HasTapMod S.P.angle.cut (r*(S.d j.1 + z.U)) 0
        (fun n w => slot n w - ∑ i, s.L (s.slot τ) i * (S.signals z.t).y j (x n w) i) := by
  simp only [State.neutralTest, State.marks, State.lockTest, map_add, Test.read_add,
    World.sees_sup] at hx
  obtain ⟨⟨-,hn⟩,hc,-⟩ := hx
  refine ⟨_, Eval.feeds_scaled hn j ?_ τ, ?_⟩
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hr.top _) hr0.le
  simp only [map_sum, State.scale_ask, Test.read_sum, World.sees_finset_sup,
    State.sees_ask, Finset.mem_univ, forall_true_left] at hc
  exact ((hc.2 j).2 (s.slot τ)).2

private theorem supply (hr : Ready z S m H) (v : FinPlace K) :
    Erdos364.Relative.Neutral.Supply s (S.signals z.t) (S.neutralTest z.U) S.κ_pos (z.U - z.t) v := by
  intro a ha _ L W x hx j τ
  rw [show (S.signals z.t).t j + (z.U - z.t) = S.d j.1 + z.U by
    simp only [State.signals]; ring]
  rw [map_add, Test.read_add, World.sees_sup] at hx
  obtain ⟨slot, hs, ht⟩ := slot_request hr ha hx.1 j τ
  rw [← sub_sub_cancel slot (fun i w => ∑ k,
    s.L (s.slot τ) k * (S.signals z.t).y j (x i w) k)]
  exact hs.sub (.exact ht)

variable [IsGalois ℚ K] [IsGalois R K] [Erdos364.Relative.RelativeJetAPI R K] [Profiles]

private theorem record [Nonempty A] (P : System K)
    (hz : Prepared z) (hr : Ready z S m H)
    (rule : Erdos364.Relative.Neutral.Rule P s) :
    Record z S m H P.C (fun v => P.W v S.κ) where
  neutral F hd := by
    simp only [State.cost, ← sub_div, ← mul_div_assoc, ← Finset.sum_div, ← add_div]
    apply div_le_div_of_nonneg_right _ hr.denom_pos.le
    have hl : Erdos364.Relative.Neutral.Large (S.signals z.t) s :=
      ⟨fun j => ((half_lt_self s.window.width_pos).le.trans z.width_lt.le).trans (le_add_of_nonneg_left (hr.basal j.1)),
       fun j v => (z.flag_lt v).le.trans (le_add_of_nonneg_left (hr.basal j.1))⟩
    simpa only [State.neutralTest_add, sub_zero, State.fee_neutralTest, State.flagTest]
      using rule _ _ hl (S.neutralTest_pure z.U) S.κ_pos (sub_pos.mpr z.t_lt)
        (.of_forall (supply hr)) z.small F
        (fun v hv => by_contra fun h => hv (z.covers.flag v h).1) hd
  archive v := div_le_div_of_nonneg_right (P.dom v S.κ_pos S.archive_pure) hr.denom_pos.le
  archivePlus v := by
    rw [State.cost, State.cost, ← sub_div, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hr.denom_pos.le
    simpa only [Finset.sum_singleton, State.fee_archivePlus] using
      P.pf_pure S.κ_pos {v} (S.archivePlus_pure m H)
  recession v T ht l h0 hl := by
    have htop := hr.top_pos
    have hs : l / S.top ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg h0 htop.le, (div_le_one htop).mpr hl⟩
    simp only [State.cost, ← mul_div_assoc, ← add_div, add_comm S.marks]
    exact div_le_div_of_nonneg_right
      (P.recession_add v S.κ_pos hs ht.pure S.marks) hr.denom_pos.le
  near v hv := by
    unfold State.cost
    transfer_price (P.W_transfer v S.κ_pos)
    exact fun L => near_lab L hz hv hr
  far v hv := by
    unfold State.cost
    transfer_price (P.W_transfer v S.κ_pos)
    exact fun L => far_lab L hv hr
  exchange v hv := by
    unfold State.cost
    transfer_price (P.W_transfer v S.κ_pos)
    exact fun L => exchange_lab L hz hv hr

theorem source (P : System K) (s : Erdos364.Relative.Input R K) (rule : Erdos364.Relative.Neutral.Rule P s) :
    Source s P.C := by
  obtain ⟨z,hz⟩ := exists_prepared s
  exact ⟨z, fun S m H hr => ⟨_, record P hz hr rule⟩⟩

end OAI.NumberTheory.Beal.RelativeBound
end
