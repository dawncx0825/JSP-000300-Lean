/-
Adapted from OpenAI math d8a83e95, OAI/NumberTheory/Beal/JetBounds/FlagOverlap.lean,
Apache License 2.0. The marker slots are the relative Galois group.
-/
import RelativeLeaf
import RelativeExtraction
import RelativeAvailable
import OAI.NumberTheory.Beal.JetBounds.LocalJets
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

open OAI.NumberTheory.Transcendence.Arith Profile

variable {R K : Type} [Field R] [NumberField R] [Field K] [NumberField K] [Algebra R K]
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {P : Prism v.resPrime K} {b : Budget v.resPrime}
variable {T : Frame L.series P b} {x y : W.Val (fun _ => 𝓞 K)}

variable [FiniteDimensional R K] [IsGalois R K] [Profiles] {s : Erdos364.Relative.Input R K}

namespace RelOverlap
open FlagOverlap (lower surj_lower Gets reduceTuple gets_lower)
open Erdos364.Relative (overlapCoords absAut gain)

variable {F : Fold v.resPrime s.window} {A U d : ℝ} {c : Cut} {N : ℕ} [NeZero N]

theorem build (h : Ready T)
    (hA : (s.flag v).w/2 ≤ A) (hu : 0 ≤ U) (hd : 0 ≤ d) (hs : Sized F b d U)
    {e : ℕ} (he : s.window.hi * U ≤ e * Real.log v.resPrime.val) (hb : e*2 ≤ b.n)
    (dvd : v.resPrime.val ^ (e*2) ∣ N)
    (hg : gain s v A (F.rel_loss P) ≤ (meet T F c.J A U).cap) :
    Nonempty (Erdos364.Relative.FlagOverlap L h.pos s c d A U (F.rel_loss P) N) := by
  have bd := pow_dvd_pow v.resPrime.val hb
  obtain ⟨Q, hq, ceil⟩ := descend (A := A) (I := c.J) T hu hs.shifts he bd
  let R := Q.pull (FlagOverlap.lower dvd)
  have hc : gain s v A (F.rel_loss P) ≤ R.cap := by
    unfold R
    rwa [cap_pull _ _ (surj_lower _ dvd), ← cap_pull (FlagOverlap.lower bd) Q (surj_lower _ bd), hq]
  have via {W : World L.series} {x : overlapCoords s → W.Val (fun _ => 𝓞 K)}
      (hx : ∀ i, W.HasTapMod c d 0 (x i)) :
      Gets W c d R (reduceTuple _ W x) ↔
      Gets W c d (meet T F c.J A U) (reduceTuple _ W x) := by
    rw [← hq, gets_lower hd hx bd]
    exact gets_lower hd hx dvd
  refine ⟨⟨R.raw.shift (up d), ?_, ?_, ?_, ?_, ?_⟩⟩
  · simpa only [Probe.shift_tap, zero_add] using
      (Probe.shift_le_shift_iff (a := up d)).mpr R.floor
  · rw [add_comm d U, up_add, ← Probe.shift_tap]
    exact Probe.shift_le_shift_iff.mpr (ceil.pull hu _)
  · rw [Probe.cap, Probe.len_shift, add_sub_cancel_right, ← R.scale_cap]
    exact (scale_le _ _).mpr hc
  · intro W x hx hf
    exact (via hx).mpr (by_marker h hd hu hs hx hf)
  · intro W x hx hc ha hb
    exact (via hx).mpr (by_taps hd hu hA hx hc ha hb)

end RelOverlap

open RelOverlap

theorem rel_flagOverlap [IsGalois ℚ K]
    (s : Erdos364.Relative.Input R K) (v : FinPlace K) (A : ℝ) (hA : (s.flag v).w/2 ≤ A) :
    ∃ loss : ℝ, 0 ≤ loss ∧
    (∀ᶠ t in atTop, ∀ {κ : ℝ} (L : ScaledModel v κ) (hk : 0 < κ) (I : Sector),
      Nonempty (Erdos364.Relative.LeafPack L hk s I t loss)) ∧
    (∀ᶠ U in atTop, ∃ q : ℕ, 0 < q ∧
      ∀ {κ : ℝ} (L : ScaledModel v κ) (hk : 0 < κ)
        (N : ℕ) [NeZero N] (_ : q ∣ N) (c : Cut) (d : ℝ) (_ : 0 ≤ d),
        Nonempty (Erdos364.Relative.FlagOverlap L hk s c d A U loss N)) := by
  letI : Algebra.IsQuadraticExtension ℚ R :=
    { toFree := inferInstance, finrank_eq_two' := s.hF }
  obtain ⟨P₀,P,_,hP,C,W⟩ := Erdos364.Relative.joint_prisms v.resPrime R K
  have hp : Available v P := Erdos364.Relative.available_fixed v P hP
  obtain ⟨F⟩ := Fold.exists_fold v.resPrime s.window
  refine ⟨F.rel_loss P, F.rel_loss_nonneg P, rel_eventually_leaf hp F, ?_⟩
  filter_upwards [eventually_ge_atTop 0, eventually_gain P (C (algebraMap R K)).some W F hA] with U hu hg
  obtain ⟨e, he⟩ := exists_nat_gt (s.window.hi * U / Real.log v.resPrime.val)
  rw [div_lt_iff₀ (log_prime_pos _)] at he
  refine ⟨v.resPrime.val ^ (e*2), pow_pos v.resPrime.prop.pos _, ?_⟩
  intro κ L hk N _ dvd c d hd
  obtain ⟨b, price, size, _, _, big⟩ :=
    (hg.and ((eventually_sized F hd hu).and (ample_ge _ 0 0 (e*2)))).exists
  obtain ⟨T, hr⟩ := hp L hk b
  exact RelOverlap.build ⟨hk, hr⟩ hA hu hd size he.le big dvd (price T _)

end OAI.NumberTheory.Beal.Jets

namespace Erdos364.Relative
open NumberField OAI.NumberTheory.Beal

theorem local_jets [Profiles] (R K : Type) [Field R] [NumberField R] [Field K] [NumberField K]
    [Algebra R K] [FiniteDimensional R K] [IsGalois R K] [IsGalois ℚ K] : RelativeJetAPI R K :=
  { toJetAPI := Jets.jets K, flagOverlapRel := Jets.rel_flagOverlap }

end Erdos364.Relative
