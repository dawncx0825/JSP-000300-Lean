/-
Adapted from OpenAI math d8a83e95 under Apache 2.0.
OAI/NumberTheory/Beal/SpectralBound modules: Local Evaluation.
Modified for a quadratic base and uniform packet widths.
-/
import SpecPrep
import OAI.NumberTheory.Beal.JetBounds.MarkerReadings
import OAI.NumberTheory.Beal.ProbeCalculus.TapMatrix
import OAI.NumberTheory.Beal.WindowPrice.Read
import OAI.NumberTheory.Beal.Packet.Sees

open Erdos364.Relative (absAut)

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.RelativeBound

open RelativeCalibration Spectral ProbeCalculus WindowPrice Cone Profile
open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {R : Type} [Field R] [NumberField R] [Algebra R K] {s : Erdos364.Relative.Input R K} {q : ℕ} {A : Type} [Fintype A]
variable {S : State s q A} {v : FinPlace K}

theorem Scene.flagH_mem (z : Scene s) (i : Coord s.m) :
    flagH s z.U z.t v i ∈ Set.Icc 0 z.U :=
  Act.mix_h_mem s v (sub_nonneg.mpr (z.flag_lt v).le) (z.flag_add_lt v).le (.inl i)

open Matrix

variable {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}

def Tapped (W : World L.series) (c : Cut) (d : ℝ) (m : ℕ) {J : Type}
    (x : W.Val (fun _ => J → 𝓞 K)) : Prop :=
  ∀ i, W.HasTapMod c d m (fun n w => x n w i)

def Flagged (W : World L.series) (z : Scene s) (c : Cut) (d : ℝ)
    (x : W.Val (fun _ => Coord s.m → 𝓞 K)) : Prop :=
  ∀ i, W.HasTapMod c (d + flagH s z.U z.t v i) 0
    (fun n w => (cipherFlag s v *ᵥ x n w) i)

variable {z : Scene s} {c : Cut} {d : ℝ} {m : ℕ}

section

variable {x y : W.Val (fun _ => Coord s.m → 𝓞 K)}

theorem Tapped.left (h : Tapped W c d m (x+y)) (hy : Tapped W c d m y) :
    Tapped W c d m x := by
  rw [← add_sub_cancel_right x y]
  exact fun i => (h i).sub (hy i)

theorem Flagged.left (h : Flagged W z c d (x+y)) (hy : Flagged W z c d y) :
    Flagged W z c d x := by
  rw [← add_sub_cancel_right x y]
  intro i
  simp only [Pi.sub_apply, mulVec_sub]
  exact (h i).sub (hy i)

theorem Flagged.basal (h : Flagged W z c d x) : Tapped W c d 0 x :=
  (World.hasTapMod_mulVec_iff (cipherFlag_unit s v)).mp
    (fun i => (h i).mono (le_add_of_nonneg_right (z.flagH_mem i).1))

theorem flagged_iff :
    Flagged W z c d x ↔
      (∀ i, W.HasTapMod c (d + z.U) 0 (fun n w => cipherVal s (x n w) i)) ∧
        (∀ i, W.HasTapMod c (d + flagH s z.U z.t v (.inr i)) 0
          (fun n w => flagVal s v (x n w) i)) := by
  simp only [Flagged, cipherFlag_mulVec, Sum.forall]
  rfl

theorem flagged_of_at (ht : W.Typed c.I x) (hf : W.At 0 x)
    {H : ℝ} (ha : W.At (up H) x) (hle : d + z.U ≤ H) :
    Flagged W z c d x := by
  intro i
  let f := fun p => (cipherFlag s v *ᵥ p) i
  exact World.hasTapMod_of_at (ht.map (fun _ => f)) (hf.map (fun _ => f))
    (ha.map (fun _ => f)) (fun _ _ => by
      simpa using (add_le_add_right (z.flagH_mem (v := v) i).2 d).trans hle)

end

variable {J : Type}

/-- Coordinatewise reduction. -/
def residue (m : ℕ) : (J → 𝓞 K) →+ (J → ModO K m) where
  toFun x i := modO m (x i)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

theorem Tapped.dvd {x : W.Val (fun _ => J → 𝓞 K)} (h : Tapped W c d 0 x) :
    Tapped W c d m x := fun i => (h i).dvd (dvd_zero _)

variable [NeZero m]

theorem tapped_iff [Finite J] {x : W.Val (fun _ => J → 𝓞 K)}
    (ht : W.Typed c.I x) (hf : W.At 0 x) :
    Tapped W c d m x ↔ W.Has (Probe.mask (I := c.I) c.J 0 (up d))
      (fun n w => residue m (x n w)) := by
  rw [World.has_mask_pi c.le]
  exact forall_congr' fun i => World.hasTapMod_iff_mod
    (ht.map (fun _ a => a i)) (hf.map (fun _ a => a i))

section

variable {x y : W.Val (fun _ => Coord s.m → 𝓞 K)} {hk : 0 < κ}

/-- Portal probe on y, from flagging x+y, feeding x, tapping y basally. -/
theorem Flagged.flagOverlap
    (P : Erdos364.Relative.FlagOverlap L hk s c d z.t z.U (z.loss v) m)
    (h : Flagged W z c d (x + y)) (hy : Tapped W c d 0 y)
    (feed : ∀ τ, L.Feeds W c ⟨absAut τ, s.window.scale κ hk⟩ (d+z.U)
      (fun n w => x n w (.inl (s.slot τ)))) :
    W.Has (P.probe.focus c.I 0) (fun n w => residue m (y n w)) := by
  have hx := P.by_marker (fun i n w => x n w i) (h.basal.left hy) feed
  suffices hp : W.Has (P.probe.focus c.I 0) (fun n w => residue m ((x + y) n w)) by
    rw [← add_sub_cancel_left x y]
    simp only [Pi.sub_apply, map_sub]
    exact hp.sub hx
  obtain ⟨hc,hf⟩ := flagged_iff.mp h
  refine P.by_taps (fun i n w => (x+y) n w i) h.basal ?_ ?_ ?_
  · intro i
    apply (hc i).congr
    refine .of_forall fun n => funext fun w => ?_
    simp only [cipherVal, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply]
  · apply (hf 0).congr
    refine .of_forall fun n => funext fun w => ?_
    simp only [flagVal, Erdos364.Relative.Flag.rowA, Finset.sum_apply, Pi.smul_apply]
  · apply (hf 1).congr
    refine .of_forall fun n => funext fun w => ?_
    simp only [flagVal, Erdos364.Relative.Flag.rowB, Finset.sum_apply, Pi.smul_apply]

end

end OAI.NumberTheory.Beal.RelativeBound
end

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.RelativeBound

open RelativeCalibration Spectral ProbeCalculus WindowPrice Cone Profile
open NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {R : Type} [Field R] [NumberField R] [Algebra R K] {s : Erdos364.Relative.Input R K} {q : ℕ} {A : Type} [Fintype A]
variable {S : State s q A} {v : FinPlace K}

namespace Eval

variable {L : ScaledModel v S.κ} {W : World L.series}
  {x y : W.Val (fun _ => S.P.Assign)}
  {z : Scene s} {m : ℕ} {H : ℝ}

def X (W : World L.series) (j : A × Fin q) (x : W.Val (fun _ => S.P.Assign)) :
    W.Val (fun _ => Coord s.m → 𝓞 K) := fun n w => S.X j (x n w)

def Z (W : World L.series) (j : A × Fin q) (x : W.Val (fun _ => S.P.Assign)) :
    W.Val (fun _ => Coord s.m → 𝓞 K) := fun n w => S.Z j (x n w)

open RelativeCalibration.State (archive flagTest mixTest)

theorem sees_archive :
    W.Sees (S.archive.read L) x ↔
      W.Sees (S.oldMarks.read L) x ∧
      (∀ j, Tapped W S.P.angle.cut (S.d j.1) 0 (X W j x)) ∧
      (∀ j, Tapped W S.P.angle.cut (S.d j.1) 0 (Z W j x)) := by
  rw [archive, Test.read_add, World.sees_sup, State.sees_taps]
  apply and_congr_right
  intro hx
  rw [and_iff_right hx.assigns, ← forall_and]
  refine forall_congr' fun j => ?_
  rw [Sum.forall]
  simp only [State.resp_idle]
  simp only [Act.idle, add_zero]
  rfl

theorem sees_idle_reserve (hx : W.Assigns (fun _ => S.P.env) x) :
    W.Sees ((S.reserve .idle m H).read L) x ↔
      ∀ j, Tapped W S.P.angle.cut H m (X W j x) ∧ Tapped W S.P.angle.cut H m (Z W j x) := by
  rw [State.sees_reserve, and_iff_right hx]
  refine forall_congr' fun j => ?_
  rw [Sum.forall]
  simp only [State.resp_idle]
  rfl

theorem sees_mix :
    W.Sees ((S.mixTest z.U z.t v).read L) x ↔
      W.Sees (S.oldMarks.read L) x ∧ W.Sees (S.newMarks.read L) x ∧
      (∀ j, Flagged W z S.P.angle.cut (S.d j.1) (X W j x + Z W j x)) ∧
      (∀ j, Tapped W S.P.angle.cut (S.d j.1) 0 (Z W j x)) := by
  rw [mixTest, State.marks, add_assoc, Test.read_add, World.sees_sup]
  refine and_congr_right fun hx => ?_
  rw [Test.read_add, World.sees_sup, State.sees_taps, and_iff_right hx.assigns]
  refine and_congr_right fun _ => ?_
  rw [← forall_and]
  refine forall_congr' fun j => ?_
  rw [Sum.forall]
  simp only [State.resp_mix, ← cipherFlag_mulVec]
  simp only [Act.mix, Sum.elim_inl, Sum.elim_inr, add_zero]
  rfl

theorem sees_flag :
    W.Sees ((S.flagTest z.U z.t v).read L) x ↔
      W.Sees (S.oldMarks.read L) x ∧ W.Sees (S.newMarks.read L) x ∧
      (∀ j, Flagged W z S.P.angle.cut (S.d j.1) (X W j x)) ∧
      (∀ j, Tapped W S.P.angle.cut (S.d j.1) 0 (Z W j x)) := by
  rw [flagTest, State.neutralTest, add_assoc, State.lockTest, add_right_comm _ (∑ _, _) _,
    S.flagTaps_eq z.U, State.marks, add_assoc, Test.read_add, World.sees_sup]
  refine and_congr_right fun hx => ?_
  simp only [Test.read_add, World.sees_sup, Test.read_sum, World.sees_finset_sup,
    State.sees_ask, hx.assigns, true_and, Finset.mem_univ, forall_true_left,
    flagged_iff, forall_and]
  rfl

/-- Splicing recovers archive. -/
theorem archive_unswap
    (hx : W.Assigns (fun _ => S.P.env) x)
    (h₁ : W.Sees (S.archive.read L) (fun n w => S.splice (x n w) (y n w)))
    (h₂ : W.Sees (S.archive.read L) (fun n w => S.splice (y n w) (x n w))) :
    W.Sees (S.archive.read L) x := by
  rw [sees_archive, State.oldMarks, Packet.sees_markers] at h₁ h₂ ⊢
  refine ⟨⟨hx,?_⟩, h₁.2.1, h₂.2.2⟩
  rintro ⟨a,i|i⟩
  · exact h₁.1.2 (a,.inl i)
  · exact h₂.1.2 (a,.inr i)

theorem new_unswap
    (hx : W.Assigns (fun _ => S.P.env) x)
    (h : W.Sees (S.newMarks.read L) (fun n w => S.splice (x n w) (y n w))) :
    W.Sees (S.newMarks.read L) x := by
  simp only [State.newMarks_eq_sum, Test.read_sum, World.sees_finset_sup,
    Packet.sees_marker] at h ⊢
  exact ⟨hx, fun a ha => ⟨hx, fun τ ht => ⟨hx, ((h.2 a ha).2 τ ht).2⟩⟩⟩

/-- Current markers give feeds on primed X packets. Works also at any
changed depth (used in neutral substitution). -/
theorem feeds_scaled {r t : ℝ}
    (h : W.Sees ((S.newMarks.scale r).read L) x)
    (j : A × Fin q) (le : 4*t ≤ r*S.top) (τ : Gal(K/R)) :
    L.Feeds W S.P.angle.cut ⟨absAut τ,S.band⟩ t
      (fun n w => S.X j (x n w) (.inl (s.slot τ))) := by
  simp only [State.newMarks_eq_sum, map_sum, Packet.scale_marker, Test.read_sum,
    World.sees_finset_sup, Packet.sees_marker] at h
  unfold State.X State.primed
  refine ScaledModel.Feeds.pointwise_sum fun a _ => ?_
  exact (S.P.feeds_out x (a,.inl (.inl (s.slot τ))) le
    (((h.2 a (Finset.mem_univ _)).2 τ (Finset.mem_univ _)).2) _).smul _

theorem archive_of_mix (h : W.Sees ((S.mixTest z.U z.t v).read L) x) :
    W.Sees (S.archive.read L) x := by
  obtain ⟨ho, -, hf,hz⟩ := sees_mix.mp h
  exact sees_archive.mpr ⟨ho, fun j => (hf j).basal.left (hz j), hz⟩

theorem X_spliceVal (j : A × Fin q) :
    X W j (fun n w => S.splice (x n w) (y n w)) = X W j x := by
  funext n w
  exact S.X_splice j (x n w) (y n w)

theorem Z_spliceVal (j : A × Fin q) :
    Z W j (fun n w => S.splice (x n w) (y n w)) = Z W j y := by
  funext n w
  exact S.Z_splice j (x n w) (y n w)

set_option maxHeartbeats 750000 in
theorem flag_unswap
    (hr : Ready z S m H)
    (hx : W.Assigns (fun _ => S.P.env) x)
    (hy : W.Assigns (fun _ => S.P.env) y)
    (h₁ : W.Sees ((S.mixTest z.U z.t v).read L) (fun n w => S.splice (x n w) (y n w)))
    (h₂ : W.Sees (S.archive.read L) (fun n w => S.splice (y n w) (x n w)))
    (ha : W.At (up H) y) :
    W.Sees ((S.flagTest z.U z.t v).read L) x := by
  have ho' := archive_unswap (S:=S) (x:=x) (y:=y) hx
    (archive_of_mix (z:=z) (S:=S) h₁) h₂
  obtain ⟨ho, -, hz⟩ := (sees_archive (S:=S) (x:=x)).mp ho'
  obtain ⟨-, hn,hf,-⟩ := (sees_mix (S:=S) (z:=z)).mp h₁
  refine (sees_flag (S:=S) (z:=z) (x:=x)).mpr
    ⟨ho, new_unswap (S:=S) (x:=x) (y:=y) hx hn, ?_, hz⟩
  intro j
  have hs : Flagged W z S.P.angle.cut (S.d j.1) (X W j x + Z W j y) := by
    have h := hf j
    rw [X_spliceVal,Z_spliceVal] at h
    exact h
  apply hs.left
  exact flagged_of_at (W:=W) (z:=z) (c:=S.P.angle.cut) (d:=S.d j.1)
    (x:=Z W j y) (H:=H) (hy.typed (.of_forall fun _ => S.P.typed (S.Z j)))
    (hy.zero.map (fun _ => S.Z j)) (ha.map (fun _ => S.Z j)) (hr.ceil j.1)

end Eval
end OAI.NumberTheory.Beal.RelativeBound
end
