/-
Adapted from OpenAI math d8a83e95 under Apache 2.0.
OAI/NumberTheory/Beal/SpectralBound modules: Setup.
Modified for a quadratic base and uniform packet widths.
-/
import SpecDisc

open Erdos364.Relative (absAut)

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.RelativeBound
open RelativeCalibration Spectral Cone ProbeCalculus
open NumberField OAI.NumberTheory.Transcendence.Arith Filter

variable {K : Type} [Field K] [NumberField K] {R : Type} [Field R] [NumberField R] [Algebra R K] (s : Erdos364.Relative.Input R K)

def LeafReady (v : FinPlace K) (l loss : ℝ) : Prop :=
  ∀ {κ} (L : ScaledModel v κ) (hk : 0 < κ) (I : Sector),
    Nonempty (Erdos364.Relative.LeafPack L hk s I l loss)

def HasOverlap (v : FinPlace K) (t U loss : ℝ) (M : ℕ) : Prop :=
  ∀ {κ} (L : ScaledModel v κ) (hk : 0 < κ)
    (m : ℕ) [NeZero m] (_ : M ∣ m) (c : Cut) (d : ℝ) (_ : 0 ≤ d),
    Nonempty (Erdos364.Relative.FlagOverlap L hk s c d t U loss m)

structure Prepared {s : Erdos364.Relative.Input R K} (z : Scene s) : Prop where
  leaf (v) : v ∈ z.small → LeafReady s v z.low (z.loss v)
  flagOverlap (v) : v ∈ z.small → HasOverlap s v z.t z.U (z.loss v) z.M

theorem exists_prepared [IsGalois ℚ K] [Erdos364.Relative.RelativeJetAPI R K] : ∃ z : Scene s, Prepared z := by
  classical
  obtain ⟨S, hS⟩ := exists_covers s
  obtain ⟨b,hb⟩ : ∃ b, ∀ v, (s.flag v).w ≤ b := by
    obtain ⟨t, ht⟩ := ((s.finite.image (fun v ↦ (s.flag v).w)).insert 0).bddAbove
    refine ⟨t, fun v ↦ ht ?_⟩
    by_cases hv : (s.flag v).Null
    · exact Or.inl hv.1
    · exact Or.inr ⟨v, hv, rfl⟩
  obtain ⟨t,hwt,hbt⟩ := ((eventually_gt_atTop s.window.width).and
    (eventually_gt_atTop (b/2))).exists
  have ht (v) : (s.flag v).w / 2 < t := by linarith [hb v]
  choose loss _ leaf flagOverlap using fun v => Erdos364.Relative.RelativeJetAPI.flagOverlapRel s v t (ht v).le
  have hl : ∀ᶠ l in atTop, ∀ v ∈ S, LeafReady s v l (loss v) :=
    S.eventually_all.mpr fun v _ => leaf v
  obtain ⟨l,hlpos,hleaf⟩ := ((eventually_gt_atTop 0).and hl).exists
  have hU : ∀ᶠ U in atTop, ∀ v ∈ S, ∃ q > 0, HasOverlap s v t U (loss v) q :=
    S.eventually_all.mpr fun v _ => flagOverlap v
  obtain ⟨U,hU',htu,hu⟩ := (hU.and ((eventually_gt_atTop t).and
    (eventually_gt_atTop (t + b/2)))).exists
  choose! q hq hp using hU'
  refine ⟨⟨S,hS,t,U,hwt,htu,ht,fun v => by linarith [hb v],l,hlpos,loss,
    ∏ v ∈ S, q v, Finset.prod_pos hq⟩, hleaf, ?_⟩
  intro v hv κ L hk m _ dvd
  exact hp v hv L hk m ((Finset.dvd_prod_of_mem q hv).trans dvd)

end OAI.NumberTheory.Beal.RelativeBound
end
