/-
Adapted from OpenAI math d8a83e95, OAI/NumberTheory/Beal/JetBounds/Mark.lean,
Apache License 2.0. The marker slots are the relative Galois group.
-/
import RelativeJetLaws
import OAI.NumberTheory.Beal.JetBounds.Mark
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.Beal.Jets
open ProbeCalculus Cone Filter NumberField
open ProbeCalculus.BProbe

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
open OAI.NumberTheory.Transcendence.Arith Spectral

variable {R K : Type} [Field R] [NumberField R] [Field K] [NumberField K] [Algebra R K]
variable {v : FinPlace K} {P : Prism v.resPrime K} {s : Erdos364.Relative.Input R K}
variable {b : Budget v.resPrime}

variable {I : Sector}
variable (F : Fold v.resPrime s.window)

/-! ## Marker -/

namespace Frame

variable (T : Frame L P b)

def rel_entry (i : s.Rows) (k) : (s.Rows → b.alphabet K) →+ T.X k :=
  (T.lit k).comp (Pi.evalAddMonoidHom _ i)

/-- Marker of depth j. A profile for each folded piece. -/
def rel_mark (I : Sector) (j : ℕ) (g : Band → Strip b) :
    BProbe L I (fun _ => s.Rows → b.alphabet K) :=
  F.parts.sup fun D =>
    (F.shifts D).sup fun m =>
      Finset.univ.sup fun τ =>
        (T.jet I (branch v m (Erdos364.Relative.absAut τ)) j (g D)).pull (T.rel_entry (s.slot τ))

theorem rel_mark_le {j : ℕ} {g : Band → Strip b} {Q} :
    T.rel_mark F I j g ≤ Q ↔
      ∀ D ∈ F.parts, ∀ m ∈ F.shifts D, ∀ τ,
        (T.jet I (branch v m (Erdos364.Relative.absAut τ)) j (g D)).pull (T.rel_entry (s.slot τ)) ≤ Q := by
  simp [rel_mark, Finset.sup_le_iff]

end Frame

/-! ## Regrouping by rows -/

namespace Fold

/-- Channels occupying a row on a folded piece. -/
def rel_group (D : Band) (i : s.Rows) : Finset (ℕ × Gal(K/R)) :=
  ((F.shifts D) ×ˢ Finset.univ).filter fun k => s.slot k.2 = i

theorem rel_group_mem {D : Band} {i : s.Rows} {k} :
    k ∈ F.rel_group D i ↔ k.1 ∈ F.shifts D ∧ s.slot k.2 = i := by simp [rel_group]

theorem rel_group_card [FiniteDimensional R K] [IsGalois R K] (D : Band) :
    ∑ i, ((F.rel_group D i).card : ℝ) =
      (F.shifts D).card * (Module.finrank R K : ℝ) := by
  simpa [rel_group, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank] using
    Finset.sum_fiberwise ((F.shifts D) ×ˢ Finset.univ)
      (fun k => s.slot k.2) (fun _ => (1:ℝ))

def rel_channel (v : FinPlace K) (k : ℕ × Gal(K/R)) : Slot v.resPrime K :=
  branch v k.1 (Erdos364.Relative.absAut k.2)

theorem rel_channel_inj (v : FinPlace K) : Function.Injective (rel_channel (R:=R) v) :=
  fun _ _ he =>
    let h := congrArg Prod.fst he
    Prod.ext h (AlgEquiv.ext fun x => DFunLike.congr_fun (emb_inj v (congrArg Prod.snd he)) x)

def rel_collisions (P : Prism v.resPrime K) (D : Band) (i : s.Rows) : ℝ :=
  letI : LinearOrder (ℕ × Gal(K/R)) := IsWellOrder.linearOrder WellOrderingRel
  P.contacts (F.rel_group D i) (rel_channel v)

/-- Contact rel_loss at scale 1, depth 1. -/
def rel_loss (P : Prism v.resPrime K) : ℝ :=
  ∑ D ∈ F.parts, D.width * ∑ i, F.rel_collisions P D i

theorem rel_loss_nonneg (P : Prism v.resPrime K) : 0 ≤ F.rel_loss P := by
  let : LinearOrder (ℕ × Gal(K/R)) := IsWellOrder.linearOrder WellOrderingRel
  exact Finset.sum_nonneg fun D _ => mul_nonneg D.width_pos.le
    (Finset.sum_nonneg fun i _ => P.contacts_nonneg (F.rel_group D i) (rel_channel v))

end Fold

namespace Frame

variable (T : Frame L P b)

def rel_batch (I : Sector) (j : ℕ) (g : Band → Strip b) (D : Band) (i : s.Rows) :
    BProbe L I T.X :=
  T.joint I j (F.rel_group D i) (Fold.rel_channel v) (g D)

theorem rel_regroup (I : Sector) (j : ℕ) (g : Band → Strip b) :
    T.rel_mark F I j g =
      Finset.univ.sup fun i =>
        ((F.parts.sup (fun D => T.rel_batch F I j g D i)).pull T.lit).pull
          (fun _ => Pi.evalAddMonoidHom _ i) := by
  apply eq_of_forall_ge_iff
  intro Q
  simp only [rel_mark_le, pull_pull, rel_batch, joint, pull_finset_sup, Finset.sup_le_iff,
    Finset.mem_univ, true_implies, F.rel_group_mem]
  constructor
  · rintro h _ D hd ⟨m,τ⟩ ⟨hm, rfl⟩
    exact h D hd m hm τ
  · exact fun h D hd m hm τ => h _ D hd (m, τ) ⟨hm, rfl⟩

end Frame

/-! ## Height and budget thresholds -/

namespace Fold

structure rel_Active (P : Prism v.resPrime K) (j : ℕ) (g : Band → Strip b)
    (t x : ℝ) (hx : 0 < x) : Prop where
  pos : 0 ≤ t
  shifts_ok D : D ∈ F.parts → ∀ m ∈ F.shifts D, m ≤ b.shifts
  flat D : D ∈ F.parts → (g D).Flat (D.scale x hx) t
  high D : D ∈ F.parts → ∀ i, (g D).High (D.scale x hx) ((j:ℝ)^2 * F.rel_collisions P D i)

theorem rel_eventually_active (P : Prism v.resPrime K) (j : ℕ) (x : ℝ) (hx : 0 < x) :
    ∀ᶠ t in atTop, ∀ᶠ b in ample v.resPrime,
      F.rel_Active P j (fun D => Strip.rect b (D.scale x hx) t) t x hx := by
  have h : ∀ᶠ t in atTop, ∀ D ∈ F.parts, ∀ i,
      (j:ℝ)^2 * F.rel_collisions P D i / (D.scale x hx).lo ≤ t := by
    simp only [eventually_all_finset]
    exact fun _ _ => eventually_all.mpr fun _ => eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop 0, h] with t ht h
  have flat : ∀ᶠ b in ample v.resPrime, ∀ D ∈ F.parts,
      (Strip.rect b (D.scale x hx) t).Flat (D.scale x hx) t :=
    (eventually_all_finset _).mpr fun _ _ => ample_rect _ _ ht
  have sh : ∀ᶠ b in ample v.resPrime, ∀ D ∈ F.parts, ∀ m ∈ F.shifts D, m ≤ b.shifts := by
    simp only [eventually_all_finset]
    exact fun _ _ _ _ => ample_shifts ..
  filter_upwards [sh, flat] with b hsh hf
  refine ⟨ht, hsh, hf, fun D hd i => ⟨(hf D hd).onBand, fun r hr => ?_⟩⟩
  rw [(hf D hd).of_mem hr]
  exact ((div_le_iff₀' (D.scale x hx).pos).mp (h D hd i)).trans
    (mul_le_mul_of_nonneg_right hr.1 ht)

end Fold

variable {F} {j : ℕ} {g : Band → Strip b} {t x : ℝ} {hx : 0 < x}

namespace Fold.rel_Active
variable (a : F.rel_Active P j g t x hx)
include a

theorem separated : (F.parts : Set Band).Pairwise fun D E => Disjoint (g D) (g E) :=
  fun D hd E he ne =>
    (a.flat D hd).onBand.disjoint (a.flat E he).onBand
      (Set.disjoint_left.mpr fun _ hr hr' =>
        Set.disjoint_left.mp (F.disjoint hd he ne)
          ((D.mem_scale _ _).mp hr) ((E.mem_scale _ _).mp hr'))

theorem bound (D) (hd : D ∈ F.parts) :
    g D ≤ Strip.rect b ((base v.resPrime s.window).scale x hx) t := by
  refine (Strip.le_rect a.pos).mpr ⟨(a.flat D hd).onBand.mono ?_, (a.flat D hd).ceil⟩
  exact fun _ hr => (Band.mem_scale ..).mpr (F.sub D hd ((D.mem_scale ..).mp hr))

theorem simple : (F.parts.sup g).Simple := by
  refine ⟨(base v.resPrime s.window).scale x hx, ?_,
    ((Strip.le_rect a.pos).mp (Finset.sup_le a.bound)).1⟩
  exact mul_left_comm ..

end Fold.rel_Active

/-! ## Capacity -/

namespace Frame

variable (T : Frame L P b)
variable (a : F.rel_Active P j g t x hx)
include a

theorem rel_sum_batch (I : Sector) :
    (T.rel_mark F I j g).cap = ∑ D ∈ F.parts, ∑ i, (T.rel_batch F I j g D i).cap := by
  rw [rel_regroup, cap_tuple, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have le (D) (_ : D ∈ F.parts) : T.rel_batch F I j g D i ≤ T.F I (g D) :=
    T.joint_le I j (F.rel_group D i) (Fold.rel_channel v) (g D)
  rw [T.cap_lit a.simple (T.le_F_sup _ _ le)]
  exact T.additive_split _ _ le a.separated

theorem rel_cap_batch (I : Sector) (hj₀ : 1 ≤ j) (hj : j ≤ 2)
    (D) (hd : D ∈ F.parts) (i : s.Rows) :
    (T.rel_batch F I j g D i).cap =
      (j:ℝ) * (F.rel_group D i).card * (D.len * t : ℝ)
      - ((j:ℝ)^2 / x) * (D.width * F.rel_collisions P D i) := by
  let : LinearOrder (ℕ × Gal(K/R)) := IsWellOrder.linearOrder WellOrderingRel
  have high : (g D).High (D.scale x hx)
      ((j:ℝ)^2 * P.contacts (F.rel_group D i) (Fold.rel_channel v)) :=
    a.high D hd i
  rw [rel_batch, T.cap_joint I
      (fun k hk => a.shifts_ok D hd _ ((F.rel_group_mem).mp hk).1)
      (Fold.rel_channel_inj (R:=R) v).injOn hj₀ hj high,
    (a.flat D hd).area, Band.len_scale, Band.width_scale, Fold.rel_collisions]
  ring

theorem rel_cap_mark [FiniteDimensional R K] [IsGalois R K] (I : Sector) (hj₀ : 1 ≤ j) (hj : j ≤ 2) :
    (T.rel_mark F I j g).cap =
      (j:ℝ) * Module.finrank R K * s.window.len * t - ((j:ℝ)^2 / x) * F.rel_loss P := by
  rw [T.rel_sum_batch a, ← F.sum_len', Finset.mul_sum, Finset.sum_mul, Fold.rel_loss,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun D hd => ?_
  simp_rw [T.rel_cap_batch a I hj₀ hj D hd]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, F.rel_group_card,
    ← Finset.mul_sum, ← Finset.mul_sum]
  ring

end Frame
end OAI.NumberTheory.Beal.Jets

