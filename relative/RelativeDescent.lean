/-
Adapted from OpenAI math d8a83e95, OAI/NumberTheory/Beal/JetBounds/OverlapDescent.lean,
Apache License 2.0. The marker slots are the relative Galois group.
-/
import RelativeMeet
import OAI.NumberTheory.Beal.JetBounds.OverlapDescent
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
open OAI.NumberTheory.Transcendence.Arith Spectral

variable {R K : Type} [Field R] [NumberField R] [Field K] [NumberField K] [Algebra R K]
variable {v : FinPlace K} {P : Prism v.resPrime K} {s : Erdos364.Relative.Input R K}
variable {b : Budget v.resPrime}

namespace RelOverlap
open Erdos364.Relative (overlapCoords absAut gain)

variable {I : Sector} {A U : ℝ} {F : Fold v.resPrime s.window}

open FlagOverlap (lower surj_lower lower_modO kill_jet)

def mulAll (n : ℕ) (i : ι) : Coord s b →+ Coord s b :=
  AddMonoidHom.pi (fun k => (mulBy (n : 𝓞 K) i).comp (Pi.evalAddMonoidHom _ k))

variable (T : Frame L P b)

theorem kill_marker (hu : 0 ≤ U)
    (hs : ∀ D ∈ F.parts, ∀ m ∈ F.shifts D, m ≤ b.shifts)
    {e : ℕ} (h : s.window.hi * U ≤ e * Real.log v.resPrime.val) :
    (marker T F I U).pull (mulAll (v.resPrime.val ^ (e*2))) = ⊥ := by
  simp only [marker, pull_finset_sup]
  refine le_bot_iff.mp (Finset.sup_le fun D hd =>
    Finset.sup_le fun m hm => Finset.sup_le fun τ _ => ?_)
  let i := branch v m (absAut τ)
  let a := v.resPrime.val ^ (e*2)
  have hl : (Strip.rect b D U).Low (e * threshold v.resPrime m) := by
    obtain ⟨onD, hc⟩ := (Strip.le_rect (b := b) (D := D) hu).mp le_rfl
    refine (onD.low hc).mono ?_
    rw [threshold, ← mul_div_assoc, ← factor, le_div_iff₀' (factor_pos v.resPrime m), ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (Band.le_iff.mp (F.tile_le hd hm)).2 hu).trans h
  let Q := T.jet I i 2 (Strip.rect b D U)
  have hk : (Q.pull T.lit).pull (mulBy (a : 𝓞 K)) = ⊥ := by
    rw [T.lit_mulBy, map_natCast, kill_jet T (i := i) (hs D hd m hm) hl, pull_bot]
  have he := congrArg (fun q => q.pull (fun _ => entry (s.slot τ))) hk
  simp only [pull_pull, pull_bot] at he
  rw [want, pull_pull]
  exact he.le

/-- Descend to precision fixed from U. -/
theorem descend (hu : 0 ≤ U)
    (hs : ∀ D ∈ F.parts, ∀ m ∈ F.shifts D, m ≤ b.shifts)
    {e : ℕ} (h : s.window.hi * U ≤ e * Real.log v.resPrime.val)
    (hd : v.resPrime.val ^ (e*2) ∣ v.resPrime.val ^ b.n) :
    ∃ Q : BProbe L I (fun _ => overlapCoords s → ModO K (v.resPrime.val ^ (e*2))),
      Q.pull (lower hd) = meet T F I A U ∧ Q.Ceil U := by
  apply exists_descend hu ((marker_ceil T hu).of_le inf_le_left) (lower hd) (surj_lower _ hd)
    (mulAll (v.resPrime.val ^ (e*2)))
  · exact le_bot_iff.mp ((pull_mono _ inf_le_left).trans_eq (kill_marker T hu hs h))
  · intro i x hx
    choose y hy using fun k => down_ker hd i (x k) (congrFun hx k)
    exact ⟨y, funext hy⟩

end RelOverlap
end OAI.NumberTheory.Beal.Jets
