/-
Adapted from OpenAI math d8a83e95, OAI/NumberTheory/Beal/JetBounds/OverlapMeet.lean,
Apache License 2.0. The marker slots are the relative Galois group.
-/
import RelativeInputPrice
import RelativeMark
import OAI.NumberTheory.Beal.JetBounds.OverlapMeet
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

/-! ## Coordinates and taps -/

abbrev Coord (s : Erdos364.Relative.Input R K) (b : Budget v.resPrime) :=
  overlapCoords s → b.alphabet K

def entry (r : s.Rows) : Coord s b →+ b.alphabet K :=
  Pi.evalAddMonoidHom _ (.inl r)

def rows : Coord s b →+ (s.Rows → b.alphabet K) :=
  AddMonoidHom.pi entry

theorem rows_surj : Function.Surjective (rows (s := s) (b := b)) :=
  fun x => ⟨Sum.elim x 0, rfl⟩

def cipher (r : s.Rows) : Coord s b →+ b.alphabet K where
  toFun x := x (.inl r) - ∑ i, modO _ (s.L r i) * x (.inr i)
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; abel

def flag (f : Fin 2 → 𝓞 K) : Coord s b →+ b.alphabet K where
  toFun x := ∑ i, modO _ (f i) * x (.inr i)
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

abbrev alpha (s : Erdos364.Relative.Input R K) (b : Budget v.resPrime) : Coord s b →+ b.alphabet K :=
  flag ((s.flag v).rowA K)

abbrev beta (s : Erdos364.Relative.Input R K) (b : Budget v.resPrime) : Coord s b →+ b.alphabet K :=
  flag ((s.flag v).rowB K)

theorem slot_eq (τ : Gal(K/R)) (x : Coord s b) :
    entry (s.slot τ) x = cipher (s.slot τ) x +
      (modO _ (s.slotHot v τ) * alpha s b x + modO _ (s.slotCold v τ) * beta s b x) := by
  have he (i) : s.L (s.slot τ) i =
      s.slotHot v τ * ((s.flag v).rowA K) i + s.slotCold v τ * ((s.flag v).rowB K) i :=
    s.slot_coords v τ i
  change x _ = x _ - (∑ i, modO _ (s.L (s.slot τ) i) * x (.inr i)) +
    (_ * (∑ i, modO _ ((s.flag v).rowA K i) * x (.inr i)) +
     _ * (∑ i, modO _ ((s.flag v).rowB K i) * x (.inr i)))
  simp only [he, map_add, map_mul, add_mul, mul_assoc, Finset.sum_add_distrib,
    ← Finset.mul_sum, sub_add_cancel]

def listen (t : ℝ) (f : Coord s b →+ b.alphabet K) : BProbe L I (fun _ => Coord s b) :=
  (tap t).pull (fun _ => f)

def taps (A U : ℝ) : BProbe L I (fun _ => Coord s b) :=
  Finset.univ.sup (fun r => listen U (cipher r)) ⊔
  (listen (A + (s.flag v).w/2) (alpha s b) ⊔ listen (A - (s.flag v).w/2) (beta s b))

/-! ## Markers -/

variable (T : Frame L P b)

def lit (f : Coord s b →+ b.alphabet K) (i) : Coord s b →+ T.X i :=
  (T.lit i).comp f

theorem covers {Q : BProbe L I (fun _ => Coord s b)} (f) {t : ℝ}
    (ht : 0 ≤ t) (h : listen t f ≤ Q) :
    Erdos364.Relative.Covers T I (lit T f) Q t := by
  intro R hr
  unfold lit
  rw [← pull_pull]
  exact (pull_mono _ ((le_tap ht).mpr (hr.pull ht _))).trans h

def want (I : Sector) (U : ℝ) (D : Band) (m : ℕ) (τ : Gal(K/R)) :
    BProbe L I (fun _ => Coord s b) :=
  (T.jet I (branch v m (absAut τ)) 2 (Strip.rect b D U)).pull (lit T (entry (s.slot τ)))

def marker (F : Fold v.resPrime s.window) (I : Sector) (U : ℝ) :=
  F.parts.sup fun D => (F.shifts D).sup fun m => Finset.univ.sup (want (s := s) T I U D m)

theorem marker_ceil (hu : 0 ≤ U) : (marker T F I U).Ceil U :=
  ceil_finset_sup hu fun _ _ => ceil_finset_sup hu fun _ _ => ceil_finset_sup hu fun _ _ =>
    (T.ceil_jet I _ 2 ((Strip.le_rect hu).mp le_rfl).2).pull hu _

theorem cap_marker :
    (marker T F I U).cap = (T.rel_mark F I 2 (fun D => Strip.rect b D U)).cap := by
  rw [← cap_pull (fun _ => rows) (T.rel_mark F I 2 _) (Eventually.of_forall fun _ => rows_surj)]
  simp only [Frame.rel_mark, pull_finset_sup, pull_pull]
  rfl

/-- The overlap meet over the high-precision alphabet, at floor zero. -/
def meet (F : Fold v.resPrime s.window) (I : Sector) (A U : ℝ) :=
  marker T F I U ⊓ taps A U

/-! ## Defect -/

variable [FiniteDimensional R K] [IsGalois R K]

abbrev Priced (s : Erdos364.Relative.Input R K) (v : FinPlace K) (P : Prism v.resPrime K) :=
  Erdos364.Relative.Priced P (Erdos364.Relative.fiber (algebraMap R K) ((emb v 1).comp (algebraMap R K)))
      (Erdos364.Relative.lifted (emb v 1) ((s.flag v).hotVal s.x))
      (Erdos364.Relative.lifted (emb v 1) ((s.flag v).coldVal s.x)) (s.flag v).scalar (s.δ v)

theorem supply_slot (hu : 0 ≤ U) (D : Band) (m : ℕ) :
    Finset.univ.sup (want T I U D m) ≤ taps A U ⊔
      Erdos364.Relative.requests T I (lit T (alpha s b)) (lit T (beta s b)) m
      (Erdos364.Relative.fiber (algebraMap R K) ((emb v 1).comp (algebraMap R K)))
      (Erdos364.Relative.lifted (emb v 1) ((s.flag v).hotVal s.x))
      (Erdos364.Relative.lifted (emb v 1) ((s.flag v).coldVal s.x)) D U := by
  apply Finset.sup_le
  intro τ _
  let j := s.slot τ
  let f := lit T (cipher j)
  let g := T.C.row (lit T (alpha s b)) (lit T (beta s b))
    (P.of (s.slotHot v τ)) (P.of (s.slotCold v τ))
  have he : ∀ᶠ i in u, ∀ x, lit T (entry j) i x = (f+g) i x := by
    filter_upwards [T.compatible (s.slotHot v τ), T.compatible (s.slotCold v τ)] with i h1 h2 x
    have lp (a) : lit T a i x = T.literal i (a x) := rfl
    simp only [f, g, lp, j, Pi.add_apply, AddMonoidHom.add_apply, Coeff.row_apply,
      slot_eq, map_add, map_mul, h1, h2]
  refine (pull_congr _ he).trans_le ((pull_add_le _ f g).trans (sup_le_sup ?_ ?_))
  · apply covers T _ hu
    · exact le_sup_of_le_left (Finset.le_sup_of_le (Finset.mem_univ j) le_rfl)
    · exact T.ceil_jet _ _ _ ((Strip.le_rect hu).mp le_rfl).2
  · unfold Erdos364.Relative.requests
    refine Finset.le_sup_of_le (Finset.mem_univ (Erdos364.Relative.slots (F:=R) (emb v 1) τ)) ?_
    simp only [Erdos364.Relative.lifted,Equiv.symm_apply_apply]
    exact le_rfl

private theorem defect_sum {X : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Finite (X i)]
    {α : Type} (d : Finset α) (f : α → BProbe L I X) (Q : BProbe L I X) :
    (d.sup f).defect Q ≤ ∑ i ∈ d, (f i).defect Q :=
  (defect_mono le_rfl (Finset.sup_le (f := fun _ => Q) (fun _ _ => le_rfl))).trans
    (defect_finset_sup d f (fun _ => Q))

theorem defect_marker (hA : (s.flag v).w/2 ≤ A) (hu : 0 ≤ U)
    (h : ∀ D ∈ F.parts, ∀ m ∈ F.shifts D, Priced s v P b A U D m) :
    (marker T F I U).defect (taps A U) ≤ Erdos364.Relative.remainder v.resPrime K
      (Erdos364.Relative.fiber (algebraMap R K) ((emb v 1).comp (algebraMap R K))).card
      (s.flag v).scalar (s.δ v) A U s.window := by
  rw [← Erdos364.Relative.sum_remainder F]
  refine (defect_sum ..).trans (Finset.sum_le_sum fun D hd =>
    (defect_sum ..).trans (Finset.sum_le_sum fun m hm => ?_))
  refine (defect_mono (supply_slot T (A := A) hu D m) le_rfl).trans ?_
  rw [sup_comm, defect, sup_right_idem, ← defect]
  apply h D hd m hm T
  · apply covers
    · change 0 ≤ A + (s.flag v).w / 2
      linarith only [hA, (s.flag v).w_nonneg]
    · exact le_sup_of_le_right le_sup_left
  · exact covers T _ (sub_nonneg.mpr hA) (le_sup_of_le_right le_sup_right)

theorem eventually_gain [IsGalois ℚ K] (P : Prism v.resPrime K)
    {P₀ : Prism v.resPrime R} (C : Erdos364.Relative.Along (algebraMap R K) P₀ P)
    (W : ∀ t : K →+* K, Nonempty (Erdos364.Relative.Along t P P))
    (F : Fold v.resPrime s.window) (hA : (s.flag v).w/2 ≤ A) :
    ∀ᶠ U in atTop, ∀ᶠ b in ample v.resPrime,
      ∀ {ι : Type} {u : Ultrafilter ι} {L : Series u} (T : Frame L P b) (I : Sector),
        gain s v A (F.rel_loss P) ≤ (meet T F I A U).cap := by
  have h : ∀ᶠ U in atTop, ∀ᶠ b in ample v.resPrime, ∀ D ∈ F.parts, ∀ m ∈ F.shifts D,
      Priced s v P b A U D m := by
    apply double_finset
    intro D _
    apply double_finset
    exact fun m _ => s.priced v C W hA D m
  filter_upwards [h, F.rel_eventually_active P 2 1 one_pos] with U hp ha
  filter_upwards [hp, ha] with b price active
  simp only [Band.scale_one] at active
  intro ι u L T I
  have hd := defect_marker T (I := I) hA active.pos price
  have h12 : ‖(12 : ℂ_[v.resPrime])‖ = v.abv 12 := by
    simpa [map_ofNat] using emb_norm v 1 (12:K)
  have he : (s.flag v).scalar.psi s.window = (s.flag v).psi := rfl
  rw [defect_inf, cap_marker, T.rel_cap_mark active I (by decide) le_rfl, Erdos364.Relative.remainder,
    Nat.cast_ofNat, Erdos364.Relative.fiber_card, discr_norm v, h12, he] at hd
  rw [gain, meet]
  linear_combination hd

end RelOverlap
end OAI.NumberTheory.Beal.Jets
