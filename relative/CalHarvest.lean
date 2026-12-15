/-
Adapted from OpenAI math d8a83e95 under Apache 2.0.
OAI/NumberTheory/Beal/Calibration modules: TaperCrop TaperHarvest.
Modified for a quadratic base and uniform packet widths.
-/
import FlatInput
import OAI.NumberTheory.Beal.JetBounds.JetLaws
import OAI.NumberTheory.Beal.Calibration.TaperRamp
import OAI.NumberTheory.Beal.ProbeCalculus.Residue
import CalRead

open Erdos364.Relative (absAut)
open OAI.NumberTheory.Beal.Calibration.Taper

/- TaperCrop.lean -/
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.RelativeCalibration.Taper

open NumberField Filter OAI.NumberTheory.Transcendence.Arith Spectral

variable {K : Type} [Field K] [NumberField K] {R : Type} [Field R] [NumberField R] [Algebra R K]

open ProbeCalculus Cone

variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
  {q : ℕ} {a : Angle} {D : Band} {H : ℝ} {N : ℕ} [NeZero N]
  (J : L.TaperPack a D H N)

/-- The taper jet in slot τ at batch coordinate i. -/
def piece (i : Fin q) (τ : Gal(K/R)) := J.jet (absAut τ) (top₁ a H i) (top₂ a H i)

/-- Combine all slots and add floor d. -/
def crop (i : Fin q) (d : ℝ) :=
  (Finset.univ.sup' Finset.univ_nonempty (piece (R:=R) J i)) ⊔ Probe.tap (up d)

theorem piece_stable (h : 0 < H) (i : Fin q) (τ : Gal(K/R)) :
    (piece J i τ).ScalarStable := by
  obtain ⟨h₁,h₂,h₃⟩ := tops a h i
  exact fun c => J.stable (absAut τ) c h₁ h₂ h₃

theorem piece_le (h : 0 < H) (i : Fin q) (τ : Gal(K/R)) :
    piece J i τ ≤ Probe.tap (up H) := by
  obtain ⟨h₁,h₂,h₃⟩ := tops a h i
  exact (J.ceil (absAut τ) h₁ h₂ h₃).trans (Probe.tap_mono (by simp [h₃]))

variable {d : ℝ}

theorem crop_ge (i : Fin q) (d : ℝ) : Probe.tap (up d) ≤ crop (R:=R) J i d := le_sup_right

theorem crop_le (h : 0 < H) (i : Fin q) (hd : d ≤ H) :
    crop (R:=R) J i d ≤ Probe.tap (up H) :=
  sup_le ((Finset.sup'_le_iff _ _).mpr fun τ _ => piece_le J h i τ)
    (Probe.tap_mono (by simp [hd]))

theorem rebate_le [IsGalois R K] (h : 0 < H) (i : Fin q) (hd : 0 ≤ d) :
    Asymptotic.const L.U (a.ω * rebate a D (Module.finrank R K) H d i) ≤
      (crop (R:=R) J i d).cap (up d) := by
  change _ ≤ (Finset.univ.sup' Finset.univ_nonempty (piece (R:=R) J i)).defect (Probe.tap (up d))
  let f : Gal(K/R) ↪ Gal(K/ℚ) := ⟨absAut, by
    intro i j he
    ext x
    exact DFunLike.congr_fun he x⟩
  let S := Finset.univ.map f
  have hs : S.Nonempty := Finset.univ_nonempty.map
  have he : Finset.univ.sup' Finset.univ_nonempty (piece (R:=R) J i) =
      S.sup' hs (fun τ => J.jet τ (top₁ a H i) (top₂ a H i)) := by
    unfold S
    rw [Finset.sup'_map]
    rfl
  rw [he, J.joint hs (fun _ => top₁ a H i) (fun _ => top₂ a H i) (fun _ _ => tops a h i) hd]
  rw [Asymptotic.const_le, Finset.sum_const, show S.card = Fintype.card Gal(K/R) by simp [S],
    ← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank, nsmul_eq_mul, rebate,
    show top₁ a H i + top₂ a H i - 2 * d = (top₁ a H i - d) + (top₂ a H i - d) by ring,
    mul_comm (Module.finrank R K : ℝ) D.len, mul_assoc D.len, ← mul_assoc a.ω]
  have hω := a.omega_pos
  have hD := D.len_pos
  gcongr <;> exact le_max_left ..

variable {x : W.Val (fun _ => 𝓞 K)}

theorem has_piece_of_unit (h : 0 < H) (i : Fin q) (τ : Gal(K/R)) (c : 𝓞 K)
    (hc : v.abv (τ⁻¹ (c:K)) = 1) (hx : W.HasTapMod a.cut d 0 x)
    (hx' : W.HasResidue ((piece J i τ).focus a.all 0) (c • x)) :
    W.HasResidue ((piece J i τ).focus a.all 0) x := by
  obtain ⟨h₁,h₂,h₃⟩ := tops a h i
  unfold piece World.HasResidue at *
  rw [← J.unit (absAut τ) c hc h₁ h₂ h₃, ← Probe.pull_focus _ _ _ a.mid_le, World.has_pull]
  refine ⟨World.has_tap.mpr ⟨hx.typed.map _, hx.floor.map _⟩, ?_⟩
  simpa only [Pi.smul_apply, smul_eq_mul, map_mul] using! hx'

theorem has_crop (i : Fin q) (hx : W.HasTapMod a.cut d 0 x)
    (hx' : ∀ τ : Gal(K/R), W.HasResidue ((piece J i τ).focus a.all 0) x) :
    W.HasResidue ((crop (R:=R) J i d).focus a.all 0) x := by
  rw [World.HasResidue, crop, Probe.focus_sup _ _ _ a.mid_le,
    Finset.apply_sup'_eq_sup'_comp _ (fun P => Probe.focus P a.all 0)
      (fun P Q => Probe.focus_sup P Q 0 a.mid_le),
    World.has_sup, World.has_sup']
  exact ⟨fun τ _ => hx' τ, hx.hasResidue_exact le_rfl⟩

end OAI.NumberTheory.Beal.RelativeCalibration.Taper
end

/- TaperHarvest.lean -/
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

variable {W : World L.series} {z : W.Val (fun _ => S.P.Assign)}
variable (h : 0 < H) (hδ : (v.resPrime.val : 𝓞 K) ∣ S.P.stage.δ)
  (ht : W.Sees (tint S L H) z)
include h hδ ht

theorem out (x : A) (k : Fin q) (τ : Gal(K/R)) :
    W.HasResidue ((piece J k τ).focus S.P.angle.all 0)
      (fun n w => S.P.out (packet s x τ) k (z n w)) := by
  obtain ⟨ha,hb,hc⟩ := tops S.P.angle h k
  let sig (i b n w) := signal S (x,i) τ b (z n w)
  have leaf (i : Fin q) (b : Bool) := realizesProfile_signal S ht (x,i) τ b
  unfold Packet.out Stage.gate Stage.mul
  apply World.hasResidue_pointwise_sum
  intro i _
  apply World.hasResidue_pointwise_sum
  intro j _
  split_ifs with he he'
  · have hh := J.supply (absAut τ) 1 (x := sig i false) (y := sig j true)
      (leaf i false) (leaf j true) ha hb hc (ramp_nonneg h i) (ramp_nonneg h j)
      (.inl (tops_feed S.P.angle h he))
    simp only [one_mul] at hh
    exact hh
  · exact J.supply (absAut τ) S.P.stage.δ (x := sig i false) (y := sig j true)
      (leaf i false) (leaf j true) ha hb hc (ramp_nonneg h i) (ramp_nonneg h j)
      (.inr ⟨hδ,tops_wrap S.P.angle he'⟩)
  · exact World.hasResidue_zero

theorem primed (j : A × Fin q) (τ : Gal(K/R)) :
    W.HasResidue ((piece J j.2 τ).focus S.P.angle.all 0)
      (fun n w => S.X j (z n w) (.inl (s.slot τ))) := by
  have hp := (piece_stable J h j.2 τ).focus S.P.angle.mid_le
  unfold State.X State.primed
  apply World.hasResidue_pointwise_sum
  intro x _
  exact (out S J h hδ ht x j.2 τ).smul hp (S.B j.1 x)

/-- The reserve row to fill in last. -/
def endpoint (s : Erdos364.Relative.Input R K) (y : Fin 2) : Letter s.m := .inl (.inr y)

variable {U t : ℝ}

omit [NeZero N] h hδ ht in
/-- Rearrange the cipher row to isolate the endpoint coefficient. -/
private theorem cipher_gap (j : A × Fin q) (y : Fin 2)
    (reserve : ∀ i, i ≠ endpoint s y →
      W.HasTapMod S.P.angle.cut H N
        (fun n w => S.resp (.pure s U t) j (z n w) i))
    (k : XCoord s.m) :
    W.HasTapMod S.P.angle.cut H N (fun n w =>
      S.X j (z n w) (.inl k) - s.L k y * S.X j (z n w) (.inr y)) := by
  have ck := reserve (.inl (.inl k)) (by simp [endpoint])
  simp only [S.resp_pure, Sum.elim_inl, cipherVal, smul_eq_mul] at ck
  have rest : W.HasTapMod S.P.angle.cut H N (fun n w =>
      ∑ l ∈ Finset.univ.erase y, s.L k l * S.X j (z n w) (.inr l)) := by
    apply World.hasTapMod_pointwise_sum
    intro l hl
    have rl := reserve (.inl (.inr l)) (by simpa [endpoint] using Finset.mem_erase.mp hl |>.1)
    simp only [S.resp_pure, Sum.elim_inl, Sum.elim_inr] at rl
    exact rl.mul_left (s.L k l)
  refine (ck.add rest).congr (.of_forall fun n => funext fun w => ?_)
  simp only [Pi.add_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y), ← sub_sub, sub_add_cancel]

/-- The endpoint response gets all taper jets. -/
theorem harvest (j : A × Fin q) {y : Fin 2} (hv : Aux s v y) {d : ℝ}
    (floor : W.HasTapMod S.P.angle.cut d 0
      (fun n w => S.resp (.pure s U t) j (z n w) (endpoint s y)))
    (reserve : ∀ i, i ≠ endpoint s y →
      W.HasTapMod S.P.angle.cut H N (fun n w => S.resp (.pure s U t) j (z n w) i)) :
    W.HasResidue ((crop (R:=R) J j.2 d).focus S.P.angle.all 0)
      (fun n w => S.resp (.pure s U t) j (z n w) (endpoint s y)) := by
  simp only [S.resp_pure, endpoint, Sum.elim_inl, Sum.elim_inr] at floor ⊢
  refine has_crop (R:=R) J _ floor fun τ => ?_
  refine has_piece_of_unit J h j.2 τ _ (hv.unit_slot τ) floor ?_
  let x (i : Coord s.m) (n w) := S.X j (z n w) i
  have hx : W.HasResidue ((piece J j.2 τ).focus S.P.angle.all 0)
      (x (.inl (s.slot τ)) - s.L (s.slot τ) y • x (.inr y)) :=
    (cipher_gap S j y reserve (s.slot τ)).hasResidue dvd_rfl (piece_le J h _ _)
  have hp : W.HasResidue ((piece J j.2 τ).focus S.P.angle.all 0) (x (.inl (s.slot τ))) :=
    primed S J h hδ ht j τ
  have hsub := hp.sub hx
  rw [sub_sub_cancel] at hsub
  exact hsub

end OAI.NumberTheory.Beal.RelativeCalibration.Taper
end
