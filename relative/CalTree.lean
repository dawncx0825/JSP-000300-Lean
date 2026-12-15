/-
Adapted from OpenAI math d8a83e95 under Apache 2.0.
OAI/NumberTheory/Beal/Calibration modules: TreeMove TreeDefinitions.
Modified for a quadratic base and uniform packet widths.
-/
import FlatInput
import OAI.NumberTheory.Beal.Calibration.TreeFrame
import CalState
import OAI.NumberTheory.Beal.Width.Laws
import CalPrimed

open Erdos364.Relative (absAut)
open OAI.NumberTheory.Beal.Calibration (SweepUpper SweepData)
open OAI.NumberTheory.Beal.Calibration.Tree (Frame)

/- TreeMove.lean -/
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.RelativeCalibration.Tree

open Real NumberField
open scoped BigOperators Classical Kronecker

variable {K : Type} [Field K] [NumberField K] {R : Type} [Field R] [NumberField R] [Algebra R K]

open Spectral Filter
variable {m : ℕ}

/-- Width increment: X packets expand twice, Z packets once. -/
def inc : Letter m → ℕ := Sum.elim (fun _ => 2) (fun _ => 1)

/-- Corresponding increment of output scale. -/
def shift (D : ℕ) (i : Letter m) : ℝ := 2 * (inc i * log D)

theorem shift_eq (D : ℕ) (i : Letter m) :
    shift D i = 4 * log D + Act.logScale (-2 * log D) i := by
  cases i <;> simp only [shift, inc, Act.logScale, Sum.elim_inl, Sum.elim_inr] <;>
    push_cast <;> ring

/-- A move producing a sound frame. One may ask for marker
credit at increment `t` if the X rows of the inverse matrix
only involve rows tapped to at least that increment.
-/
structure Move (s : Erdos364.Relative.Input R K) (D : ℕ) where
  act : Act K s.m
  vol : act.Vol (-2 * log D)
  mark : Bool
  t : ℝ
  unit : IsUnit act.mat
  cover : mark = true → ∀ i j, act.mat⁻¹ (.inl i) j ≠ 0 → t ≤ act.h j

namespace Move

variable {s : Erdos364.Relative.Input R K} {D : ℕ}
variable (a : Move s D) (b : Band)

def active (τ : Gal(K/R)) : Finset (Letter s.m) :=
  if a.mark then {.inl (.inl (s.slot τ))} else ∅

/-- One-letter frame. Each rebate uses just one active position
(and none, if markers are off). -/
def frame : Frame K (Letter s.m) Gal(K/R) where
  mat := a.act.mat
  h := a.act.h
  scale := shift D
  len σ i := 4 * log D + a.vol.len σ i
  lo := a.vol.lo
  rank := a.vol.rank
  reb τ :=
    { slot := ⟨absAut τ,b⟩
      active := a.active τ
      f := fun _ => a.t
      F := a.act.mat⁻¹
      C := 1
      D := 1 }

theorem sound : (a.frame b).Sound where
  unit := a.unit
  diag := a.vol.diag
  tri := a.vol.tri
  total := by
    intro σ
    simp only [frame, shift_eq, Finset.sum_add_distrib, a.vol.total]
  rebate := by
    intro τ
    simp only [frame]
    constructor <;> dsimp
    · exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp a.unit)
    · exact one_mul _
    · simp [Matrix.one_apply]
    · simp [Matrix.one_apply]
    · intro i hi
      by_cases h : a.mark
      · simp [active, h] at hi
        subst i; apply a.cover h
      · simp [active, h] at hi
  norm_sq := by
    intro σ i
    simp only [frame, shift_eq, mul_add, exp_add]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (a.vol.norm_sq σ i) (exp_pos _).le)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

theorem slots (i : Letter s.m) :
    (a.frame b).slots i = if a.mark then currentSlots s b i else 0 := by
  by_cases h : a.mark
  · simp only [Frame.slots, frame, active, h, ite_true, Finset.mem_singleton, currentSlots]
    rw [← Finset.sum_filter]
    refine Eq.trans ?_ (Multiset.sum_map_singleton _)
    rw [Multiset.map_map]
    rfl
  · simp [Frame.slots, frame, active, h]

section Galois
variable [IsGalois R K]

theorem count :
    (∑ i, ((a.frame b).slots i).card) =
      if a.mark then Module.finrank R K else 0 := by
  simp only [Frame.card_slots]
  rw [Finset.sum_comm]
  have : Fintype.card Gal(K/R) = Module.finrank R K :=
    (Nat.card_eq_fintype_card.symm.trans (IsGalois.card_aut_eq_finrank _ _))
  by_cases h : a.mark <;> simp [frame, active, h, this]

theorem sum_row (top : ℝ) :
    (∑ i, (a.frame b).row top i) =
      Module.finrank ℚ K * (4 * log D) * (∑ i, a.act.h i) + a.vol.pred
        + (if a.mark then 2 * b.len * (top - a.t) * Module.finrank R K else 0) := by
  simp only [Frame.row, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.mul_sum, Act.Vol.pred, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [frame, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      Embeddings.card]
    ring
  · change (∑ i, ∑ j, if i ∈ ((a.frame b).reb j).active then
        2 * b.len * (top - a.t) else 0) = _
    simp only [Frame.active_const, ← Finset.mul_sum, ← Nat.cast_sum, a.count]
    split <;> simp

theorem sum_slope :
    (∑ i, (a.frame b).slope i) =
      Module.finrank ℚ K * (∑ i : Letter s.m, shift D i)
        - (if a.mark then 2 * b.len * Module.finrank R K else 0) := by
  rw [← Fintype.card_mul_expect, Frame.mean_slope _ (a.sound b) b.len (fun _ => rfl),
    mul_sub, mul_left_comm _ (Module.finrank ℚ K : ℝ), mul_left_comm _ (2 * b.len)]
  simp only [Fintype.card_mul_expect, ← Nat.cast_sum, a.count]
  simp [frame, mul_ite]

end Galois

/-- Size invariant for appending a move. -/
structure Small (g : Rate) : Prop where
  h (i) : |a.act.h i| ≤ g.r 1
  len (σ i) : |4 * log D + a.vol.len σ i| ≤ g.r 1
  rebate : |a.t| ≤ g.r 1

theorem small_eventually : ∀ᶠ g in atTop, a.Small g := by
  filter_upwards [eventually_all.mpr (fun i => Rate.big_r |a.act.h i|),
    eventually_all.mpr (fun σ => eventually_all.mpr (fun i =>
      Rate.big_r |4 * log D + a.vol.len σ i|)), Rate.big_r |a.t|] with g h l r
  exact ⟨h,l,r⟩

/-- Idle move. -/
def idle (s : Erdos364.Relative.Input R K) (D : ℕ) : Move s D where
  act := .idle
  vol := Act.idleVol _
  mark := false
  t := 0
  unit := Act.idle_unit
  cover := by simp

/-- Negative (opposite) move. -/
def neg {U t : ℝ} {T : Trans s} (v : (Act.neg s U t T).Vol (-2 * log D)) :
    Move s D where
  act := .neg s U t T
  vol := v
  mark := false
  t := 0
  unit := Act.neg_unit ..
  cover := by simp

/-- Pure move, including markers. -/
def pure {U t : ℝ} (htu : t ≤ U) (v : (Act.pure s U t).Vol (-2 * log D)) :
    Move s D where
  act := .pure s U t
  vol := v
  mark := true
  t := t
  unit := Act.pure_unit ..
  cover := by
    rintro _ i ((j|j)|j) h
    · exact htu
    · exact le_rfl
    · exfalso; apply h
      have hh := congrArg (fun M => M (Sum.inl i) (Sum.inr j))
        (Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (Act.pure_unit s U t)))
      simpa [Matrix.mul_apply, Fintype.sum_sum_type, Act.pure, Act.xOnly, Matrix.one_apply] using hh

/-- Mixed move. Uses the coarse rebate floor 0. -/
def mix {U t : ℝ} {v : OAI.NumberTheory.Transcendence.Arith.FinPlace K}
    (ht : 0 ≤ t - (s.flag v).w / 2) (htu : t + (s.flag v).w / 2 ≤ U)
    (V : (Act.mix s U t v).Vol (-2 * log D)) : Move s D where
  act := .mix s U t v
  vol := V
  mark := true
  t := 0
  unit := Act.mix_unit ..
  cover := fun _ _ j _ => (Act.mix_h_mem s v ht htu j).1

end Move

end OAI.NumberTheory.Beal.RelativeCalibration.Tree
end

/- TreeDefinitions.lean -/
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.RelativeCalibration.Tree

open Real NumberField
open scoped BigOperators Classical Kronecker

variable {K : Type} [Field K] [NumberField K] {R : Type} [Field R] [NumberField R] [Algebra R K]

open Spectral WindowPrice

/-- Bounds for data fixed while choosing `g`. -/
structure Bounds (s : Erdos364.Relative.Input R K) (D : ℕ) (g : Rate) : Prop where
  letters : (Fintype.card (Letter s.m) : ℝ) ≤ g.r 1
  degree : (Module.finrank ℚ K : ℝ) ≤ g.r 1
  band_lo : |log s.window.lo| ≤ g.r 1
  band_hi : |log s.window.hi| ≤ g.r 1
  band_len : s.window.len ≤ g.r 1
  step : log D ≤ g.r 1

/-- Inputs to the selection procedure. -/
structure Run (s : Erdos364.Relative.Input R K) (C : TestPrice K) (D : ℕ) (g : Rate) (ε : ℝ) where
  fam : Width.Family K
  good : fam.Good C.cost g D ε
  one : 1 < D
  log_one : 1 ≤ log D
  bounds : Bounds s D g
  width : Width.API C.cost
  sweep : SweepUpper K g C.cost

/-- One node. -/
structure Node (K : Type) [Field K] [NumberField K] (A J : Type) where
  f : Frame K A J
  ix : A → ℕ

variable {s : Erdos364.Relative.Input R K} {C : TestPrice K} {D : ℕ} {g : Rate} {ε : ℝ}

variable {A J : Type}

def Node.erase (x : Node K A J) : Node K A Empty := ⟨x.f.erase, x.ix⟩

/-- Band multiplier at a level. -/
def freq (g : Rate) (l : ℕ) : ℝ :=
  exp ((g.r 10000 - l) * g.r 50000)

def band (s : Erdos364.Relative.Input R K) (g : Rate) (l : ℕ) : Band :=
  s.window.scale (freq g l) (exp_pos _)

def mgf (g : Rate) [Fintype A] (h : A → ℝ) : ℝ :=
  𝔼 i, exp (g.r (-5200) * ((𝔼 j, h j) - h i))

namespace Run

variable (r : Run s C D g ε)

def root : Node K Unit Empty where
  ix _ := g.n 500000
  f := .root (g.r 11000) (2 * (r.fam.leaf (g.n 500000)).width)

variable (l : ℕ)
variable [Fintype A] [DecidableEq A] [Fintype J]
variable (x : Node K A J)

/-- Test priced at a node. Levels don't enter directly here.
Slots and widths have already been chosen. -/
def data : SweepData K r.fam.q A J where
  P := r.fam.packet x.ix
  B := x.f.mat
  h := x.f.h
  top := g.r 200000
  slots := x.f.slots
  reb := x.f.reb
  len := x.f.len
  lo := x.f.lo
  rank := x.f.rank
  base := (𝔼 a, x.f.h a) - g.r 6000

def denom (A : Type) [Fintype A] : ℝ :=
  r.fam.angle.ω * r.fam.q * Fintype.card A

def price : ℝ := C.cost (r.data x).test / r.denom A

def gap : ℝ := r.price x - x.f.pred (g.r 200000)

/-- Invariant. `tags` witnesses each label is for a particular band
and conjugation, with no such pair used twice. -/
structure Valid : Prop where
  level : l ≤ g.n 10000
  sound : x.f.Sound
  ix (a) : x.ix a ∈ Set.Icc (g.n 500000) (g.n 500000 + 2 * l)
  scale (a) : x.f.scale a = 2 * (r.fam.leaf (x.ix a)).width
  tags : ∃ tag : J → ℕ, (∀ j, tag j < l ∧ (x.f.reb j).slot.band = band s g (tag j)) ∧
    Function.Injective (fun j => (tag j, (x.f.reb j).slot.σ))
  len (σ a) : |x.f.len σ a - 2 * (r.fam.leaf (g.n 500000)).width| ≤ l * g.r 1
  h (a) : |x.f.h a - g.r 11000| ≤ l * g.r 1
  rebate (j a) : |(x.f.reb j).f a - g.r 11000| ≤ l * g.r 1
  moment : mgf g x.f.h ≤ exp (l * g.r (-10100))

/-- Snapshot for pricing moves. Packet width indices increment by
1 or 2. -/
def snap : State s r.fam.q A where
  P := r.fam.packet (fun i => x.ix i.1 + inc i.2)
  B := x.f.mat
  d := x.f.h
  old := x.f.slots
  κ := freq g l
  κ_pos := exp_pos _
  top := g.r 200000

/-- Child for one move (accepts non-bounded moves too, which needn't
give valid children). -/
def child (a : Move s D) : Node K (A × Letter s.m) (J ⊕ Gal(K/R)) where
  ix i := x.ix i.1 + inc i.2
  f := x.f.tensor (a.frame (r.snap l x).band)

/-- Baseline price to use on snapshot: parent price with a simple
width adjustment, using the deepened packet family. -/
def refPrice : ℝ :=
  Fintype.card (Letter s.m) * r.price x +
  (𝔼 j, x.f.h j) * Module.finrank ℚ K * (∑ i : Letter s.m, shift D i)

def heights : Set ℝ :=
  {y | ∃ (A J : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Nonempty A) (_ : Fintype J)
      (x : Node K A J), r.Valid l x ∧ y = r.gap x}

structure Chosen : Prop extends r.Valid l x where
  room : l < g.n 10000
  next (y : ℝ) : y ∈ r.heights (l+1) → y ≤ r.gap x + g.r (-2000)

end Run

/-! Selection target, without parent-node data. -/

variable [Fintype A] {q : ℕ} (S : State s q A)

def Move.test (a : Move s D) : Test K S.P.env :=
  (if a.mark then S.marks else S.oldMarks) + S.taps a.act

/-- Additional predicted price for one move. -/
def Move.charge (a : Move s D) : ℝ :=
  S.b * (∑ i, a.act.h i) + a.vol.pred +
  if a.mark then 2 * Module.finrank R K * s.window.len * (S.top - (𝔼 x, S.d x) - a.t)
  else 0

/-- Snapshot and price certificate. -/
structure Sharp (C : TestPrice K) (D : ℕ) (g : Rate) (ε base : ℝ) : Prop extends S.Regular g ε where
  dvd_pow : ∃ n : ℕ, (D : 𝓞 K) ∣ S.P.stage.δ ^ n
  lower : base - g.r (-1500) ≤ S.resNet C .idle (D^2) (g.r 500000)
  upper (a : Move s D) (ha : a.Small g) :
    S.cost C (a.test S) ≤ base + a.charge S + g.r (-1500)
  bare (a : Move s D) (ha : a.Small g) (hm : a.mark = true) :
    S.cost C (S.taps a.act) ≤ base + a.charge S - S.budget + g.r 30000

end OAI.NumberTheory.Beal.RelativeCalibration.Tree
end
