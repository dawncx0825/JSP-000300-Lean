/-
Adapted from OpenAI math d8a83e95 under Apache 2.0.
OAI/NumberTheory/Beal/Calibration modules: Move MoveBounds State StateIdentities StateBounds Calibrated.
Modified for a quadratic base and uniform packet widths.
-/
import FlatInput
import OAI.NumberTheory.Beal.Spectral
import OAI.NumberTheory.Beal.Packet
import OAI.NumberTheory.Beal.Rate
import Mathlib.LinearAlgebra.Matrix.Kronecker
import OAI.NumberTheory.Beal.Packet.Laws
import Mathlib.Data.Multiset.Fintype
import OAI.NumberTheory.Beal.WindowPrice.TestPrice

open Erdos364.Relative (absAut)

/- Move.lean -/
noncomputable section
set_option autoImplicit false

open Matrix NumberField Real
open scoped BigOperators

namespace OAI.NumberTheory.Beal.RelativeCalibration

/-- Positions for graph rows. The two extra rows of L are zero. -/
abbrev XCoord (m : ℕ) := Fin m ⊕ Fin 2
abbrev Coord (m : ℕ) := XCoord m ⊕ Fin 2
abbrev Letter (m : ℕ) := Coord m ⊕ Coord m

variable {K : Type} [Field K] [NumberField K] {R : Type} [Field R] [NumberField R] [Algebra R K] {m : ℕ}

/-- An action on a single factor. -/
structure Act (K : Type) [Field K] (m : ℕ) where
  mat : Matrix (Letter m) (Letter m) (𝓞 K)
  h : Letter m → ℝ

namespace Act

/-- Z letters are shorter than X letters (w = −2 log D). -/
def logScale (w : ℝ) : Letter m → ℝ := Sum.elim (fun _ => 0) (fun _ => w)

/-- Certificate for GS lengths of the rows after column scaling. -/
structure Vol (a : Act K m) (w : ℝ) where
  len : (K →+* ℂ) → Letter m → ℝ
  lo : (K →+* ℂ) → Matrix (Letter m) (Letter m) ℂ
  rank : Letter m → ℕ
  diag : ∀ σ i, lo σ i i = 1
  tri : ∀ σ i j, lo σ i j ≠ 0 → i = j ∨ rank j < rank i ∧ a.h i ≤ a.h j
  norm_sq : ∀ σ i,
    ∑ j, ‖(lo σ * a.mat.map (fun x => σ x)) i j‖^2 * exp (2 * logScale w j)
      ≤ exp (2 * len σ i)
  total : ∀ σ, ∑ i, len σ i = ∑ j : Letter m, logScale w j

def Vol.pred {a : Act K m} {w : ℝ} (v : a.Vol w) : ℝ :=
  ∑ i, a.h i * ∑ σ, v.len σ i

def idle : Act K m where
  mat := 1
  h _ := 0

def xOnly (M : Matrix (Coord m) (Coord m) (𝓞 K)) (h : Coord m → ℝ) : Act K m where
  mat := .fromBlocks M 0 0 1
  h := Sum.elim h (fun _ => 0)

end Act

open Spectral OAI.NumberTheory.Transcendence.Arith

variable (s : Erdos364.Relative.Input R K)

/-- Cipher change of basis; last two rows are y. -/
def cipher : Matrix (Coord s.m) (Coord s.m) (𝓞 K) :=
  .fromBlocks 1 (-s.L) 0 1

/-- As cipher, incorporating the flag basis. -/
def cipherFlag (v : FinPlace K) : Matrix (Coord s.m) (Coord s.m) (𝓞 K) :=
  .fromBlocks 1 (-s.L) 0 ((RingOfIntegers.mapRingHom (algebraMap R K)).mapMatrix (s.flag v).mat)

/-- Depth increments at a uniform flag depth. -/
def pureH (U t : ℝ) : Coord s.m → ℝ :=
  Sum.elim (fun _ => U) (fun _ => t)

/-- Depth increments with flag variation. -/
def flagH (U t : ℝ) (v : FinPlace K) : Coord s.m → ℝ :=
  Sum.elim (fun _ => U) ![t + (s.flag v).w / 2, t - (s.flag v).w / 2]

def Act.pure (U t : ℝ) : Act K s.m :=
  .xOnly (cipher s) (pureH s U t)

def Act.mix (U t : ℝ) (v : FinPlace K) : Act K s.m where
  mat := .fromBlocks (cipherFlag s v) (cipherFlag s v) 0 1
  h := Sum.elim (flagH s U t v) (fun _ => 0)

end OAI.NumberTheory.Beal.RelativeCalibration
end

/- MoveBounds.lean -/
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.RelativeCalibration
open Matrix NumberField Real
open Spectral OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [NumberField K] {R : Type} [Field R] [NumberField R] [Algebra R K] {m : ℕ}

/-- The last two rows transmit a multiple of y plus a linear combination of the ciphers.
The other rows allow completion to a unimodular matrix. -/
structure Trans (s : Erdos364.Relative.Input R K) where
  N : ℕ
  pos : 0 < N
  A : Matrix (Fin 2) (XCoord s.m) (𝓞 K)
  mat : Matrix (Coord s.m) (Coord s.m) (𝓞 K)
  unit : IsUnit mat
  row : ∀ (i : Fin 2),
    mat (.inr i) = (N : 𝓞 K) • (cipher s) (.inr i)
      + ∑ j : XCoord s.m, A i j • (cipher s) (.inl j)

def Act.neg (s : Erdos364.Relative.Input R K) (U t : ℝ) (T : Trans s) : Act K s.m :=
  .xOnly T.mat (pureH s (-U) (-t))

open Filter Module

/-- Archimedean costs of the non-idle moves. -/
structure MovesAPI (s : Erdos364.Relative.Input R K) : Prop where
  pure : ∀ U t, 0 ≤ t → t ≤ U →
    ∀ w, ∃ V : (Act.pure s U t).Vol w, V.pred = (U-t) * finrank ℚ K * s.flatJ
  mix : ∀ U t v ε,
    0 ≤ t - (s.flag v).w/2 → t + (s.flag v).w/2 ≤ U → 0 < ε →
    ∀ᶠ D : ℕ in atTop, ∃ V : (Act.mix s U t v).Vol (-2 * log D),
      V.pred ≤ (U-t) * finrank ℚ K * s.flatJ + finrank ℚ K * (s.flag v).w * s.flatS v + ε
  neg : ∀ U t ε,
    0 ≤ t → t ≤ U → 0 < ε →
    ∃ T : Trans s, ∀ w, ∃ V : (Act.neg s U t T).Vol w,
      V.pred ≤ (U-t) * finrank ℚ K * (2 * log T.N - s.flatJ) + ε

variable (s : Erdos364.Relative.Input R K) (U t : ℝ) (v : FinPlace K) (T : Trans s)

lemma cipher_det : (cipher s).det = 1 := by
  rw [cipher, det_fromBlocks_zero₂₁, det_one, det_one, mul_one]

lemma cipherFlag_det : (cipherFlag s v).det = 1 := by
  rw [cipherFlag, det_fromBlocks_zero₂₁, det_one, one_mul]
  change ((RingOfIntegers.mapRingHom (algebraMap R K)).mapMatrix (s.flag v).mat).det = 1
  rw [← RingHom.map_det, (s.flag v).det, _root_.map_one]

lemma cipher_unit : IsUnit (cipher s) := by rw [isUnit_iff_isUnit_det, cipher_det]; exact isUnit_one

lemma cipherFlag_unit : IsUnit (cipherFlag s v) := by
  rw [isUnit_iff_isUnit_det, cipherFlag_det]
  exact isUnit_one

namespace Act

omit [NumberField K] in
lemma idle_unit : IsUnit (idle : Act K m).mat := isUnit_one

omit [NumberField K] in
lemma xOnly_unit {M : Matrix (Coord m) (Coord m) (𝓞 K)} (hM : IsUnit M) (h : Coord m → ℝ) :
    IsUnit (xOnly M h).mat := by
  rw [isUnit_iff_isUnit_det]
  rw [xOnly]
  dsimp
  rw [det_fromBlocks_zero₂₁,det_one,mul_one,← isUnit_iff_isUnit_det]
  exact hM

lemma pure_unit : IsUnit (Act.pure s U t).mat := xOnly_unit (cipher_unit s) _

lemma neg_unit : IsUnit (Act.neg s U t T).mat := xOnly_unit T.unit _

lemma mix_unit : IsUnit (Act.mix s U t v).mat := by
  rw [isUnit_iff_isUnit_det, mix]
  dsimp
  rw [det_fromBlocks_zero₂₁, det_one, cipherFlag_det,mul_one]
  exact isUnit_one

lemma pure_h_sum :
    ∑ i, (Act.pure s U t).h i = Fintype.card (XCoord s.m) * U + 2 * t := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [Act.pure, xOnly, pureH]

lemma mix_h_sum :
    ∑ i, (Act.mix s U t v).h i = Fintype.card (XCoord s.m) * U + 2 * t := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_two]
  simp [Act.mix, flagH]
  ring

lemma neg_h (i : Letter s.m) :
    (Act.neg s U t T).h i = -(Act.pure s U t).h i := by
  rcases i with ((i|i)|i)
  · rfl
  · rfl
  · exact (neg_zero).symm

lemma pure_h_mem {t U : ℝ} (ht : 0 ≤ t) (htu : t ≤ U) (i : Letter s.m) :
    (Act.pure s U t).h i ∈ Set.Icc 0 U := by
  rcases i with ((i|i)|i)
  · exact ⟨ht.trans htu, le_rfl⟩
  · exact ⟨ht, htu⟩
  · exact ⟨le_rfl, ht.trans htu⟩

lemma mix_h_mem {t U : ℝ} (ht : 0 ≤ t - (s.flag v).w/2) (htu : t + (s.flag v).w/2 ≤ U)
    (i : Letter s.m) :
    (Act.mix s U t v).h i ∈ Set.Icc 0 U := by
  have hh : t - (s.flag v).w/2 ≤ t + (s.flag v).w/2 := by
    linarith only [(s.flag v).w_nonneg]
  have hu := ht.trans (hh.trans htu)
  rcases i with ((i|i)|i)
  · exact ⟨hu, le_rfl⟩
  · fin_cases i
    · exact ⟨ht.trans hh, htu⟩
    · exact ⟨ht, hh.trans htu⟩
  · exact ⟨le_rfl, hu⟩

lemma neg_h_mem {t U : ℝ} (ht : 0 ≤ t) (htu : t ≤ U) (i : Letter s.m) :
    (Act.neg s U t T).h i ∈ Set.Icc (-U) 0 := by
  rw [neg_h]
  have ⟨h,h'⟩ := pure_h_mem s ht htu i
  exact ⟨neg_le_neg h', neg_nonpos.mpr h⟩

def idleVol (w : ℝ) : (idle : Act K m).Vol w where
  len _ := logScale w
  rank _ := 0
  lo _ := 1
  diag _ _ := Matrix.one_apply_eq _
  tri _ i j h := Or.inl (by simpa [Matrix.one_apply] using h)
  norm_sq σ i := by
    rw [idle]
    dsimp
    rw [one_mul, Matrix.map_one _ (by simp) (by simp)]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp
    · intro j _ h
      simp [Ne.symm h]
  total _ := rfl

lemma idle_pred (w : ℝ) : (idleVol (K := K) (m := m) w).pred = 0 := by
  unfold Vol.pred
  change ∑ i : Letter m, 0 * _ = _
  simp

end Act

end OAI.NumberTheory.Beal.RelativeCalibration
end

/- State.lean -/
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.RelativeCalibration
open WindowPrice Spectral
open Real NumberField
open scoped Kronecker Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {R : Type} [Field R] [NumberField R] [Algebra R K]

/-- A calibration snapshot with past data and a current band. The index
`A` carries the other tensor factors (outside the current level). -/
structure State (s : Erdos364.Relative.Input R K) (q : ℕ) (A : Type) where
  P : Packet K q (A × Letter s.m)
  /-- Priming basis on the A-index. -/
  B : Matrix A A (𝓞 K)
  /-- Basal tap depths. -/
  d : A → ℝ
  /-- Priming marker slots, the same for all letters in the current factor. -/
  old : A → Multiset (Slot K)
  /-- Frequency scale for current level: markers generating jets on κ times
  the spectral band. This will be the thermal coefficient in synthesis. -/
  κ : ℝ
  κ_pos : 0 < κ
  /-- Marker depth. -/
  top : ℝ

variable {s : Erdos364.Relative.Input R K}

/-- Current slots assign marker τ to the `slot τ` row in the first block
of packets ("X"). -/
def currentSlots (s : Erdos364.Relative.Input R K) (D : Band) (i : Letter s.m) : Multiset (Slot K) :=
  (Finset.univ.filter (fun τ => i = .inl (.inl (s.slot τ)))).val.map fun τ => ⟨absAut τ, D⟩

namespace State

variable {q : ℕ} {A : Type} (S : State s q A)

/-- Current band (target, actual frequencies). -/
def band : Band := s.window.scale S.κ S.κ_pos

def oldSlots (j : A × Letter s.m) : Multiset (Slot K) :=
  S.old j.1

def newSlots (j : A × Letter s.m) : Multiset (Slot K) :=
  currentSlots s S.band j.2

variable [Fintype A]

/-- Normalize system costs by the output sector mass times batch size
times #A. Costs for different letters are summed, not averaged. -/
def denom : ℝ := S.P.angle.ω * q * Fintype.card A

def oldMarks : Test K S.P.env :=
  S.P.markers S.oldSlots S.top

def newMarks : Test K S.P.env :=
  S.P.markers S.newSlots S.top

def marks : Test K S.P.env :=
  S.oldMarks + S.newMarks

/-- Exact taps after priming basis and current move. -/
def taps (a : Act K s.m) : Test K S.P.env :=
  S.P.taps (S.B ⊗ₖ a.mat) (fun j => S.d j.1 + a.h j.2)

/-- Reserve after priming basis and current move. -/
def reserve (a : Act K s.m) (m : ℕ) (H : ℝ) : Test K S.P.env :=
  S.P.taps (S.B ⊗ₖ a.mat) (fun _ => H) m

/-- Capacity increment from the exact taps to the reserve, in system
normalization (assuming H above all depths). -/
def resCost (a : Act K s.m) (m : ℕ) (H : ℝ) : ℝ :=
  𝔼 x : A, ∑ i, (H - (S.d x + a.h i)) * (Module.finrank ℚ K * log m)

/-- Mean number of old markers per packet per leaf. -/
def h : ℝ := 𝔼 x : A, (Multiset.card (S.old x) : ℝ)

/-- Average X packet width (we impose agreement across X letters). -/
def width : ℝ :=
  𝔼 x : A, (S.P.leaf (x, .inl (.inr 0))).width

/-- Budget for all markers, ignoring leaf band enlargement, normalized. -/
def budget : ℝ :=
  2 * s.window.len * S.top *
    (Fintype.card (Letter s.m) * S.h + Module.finrank R K)

/-- Effective coefficient per depth, after old-slot corrections. -/
def b : ℝ :=
  2 * Module.finrank ℚ K * S.width - 2 * s.window.len * S.h

/-- Scale conditions also useful in calibration itself. -/
structure Regular (g : Rate) (ε : ℝ) : Prop where
  d_bounds (x : A) : S.d x ∈ Set.Icc 0 (g.r 12000)
  top : S.top = g.r 200000
  q_lo : g.n 10000000 ≤ q
  q_hi : q ≤ g.n 100000000
  eta : S.P.angle.η = g.r (-1000000000)
  width_le (i) : (S.P.leaf i).width ≤ g.r 510000
  width_flat (x : A) (i j : Coord s.m) :
    (S.P.leaf (x, .inl i)).width = (S.P.leaf (x, .inl j)).width
  shaped (i) : (S.P.leaf i).Shaped ε
  count (x : A) : Multiset.card (S.old x) ≤ g.n 12000
  len (x : A) (z : Slot K) : z ∈ S.old x → z.band.len = s.window.len
  freq (x : A) (z : Slot K) : z ∈ S.old x →
    z.band.lo / S.κ ∈ Set.Icc (exp (g.r 49000)) (exp (g.r 70000))

end State

end OAI.NumberTheory.Beal.RelativeCalibration
end

/- StateIdentities.lean -/
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.RelativeCalibration
open WindowPrice Spectral
open Real NumberField
open scoped Kronecker Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {R : Type} [Field R] [NumberField R] [Algebra R K]

theorem sum_currentSlots (s : Erdos364.Relative.Input R K) (D : Band)
    {M : Type*} [AddCommMonoid M] (f : Letter s.m → Slot K → M) :
    ∑ i, ((currentSlots s D i).map (f i)).sum =
      ∑ τ : Gal(K/R), f (.inl (.inl (s.slot τ))) ⟨absAut τ,D⟩ := by
  simp only [currentSlots, Multiset.map_map]
  change ∑ i, ∑ τ ∈ Finset.univ.filter (fun τ => i = Sum.inl (.inl (s.slot τ))),
    f i ⟨absAut τ,D⟩ = _
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

namespace State

variable {s : Erdos364.Relative.Input R K} {q : ℕ} {A : Type} [Fintype A] (S : State s q A)

theorem denom_pos [Nonempty A] (hq : 0 < q) : 0 < S.denom :=
  mul_pos (mul_pos S.P.angle.omega_pos (by positivity)) (by positivity)

theorem newMarks_eq_sum :
    S.newMarks = ∑ x : A, ∑ τ : Gal(K/R),
      S.P.marker (x, .inl (.inl (s.slot τ))) ⟨absAut τ,S.band⟩ S.top := by
  unfold newMarks Packet.markers
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun x _ =>
    sum_currentSlots s S.band (fun i z => S.P.marker (x,i) z S.top)

end State
end OAI.NumberTheory.Beal.RelativeCalibration
end

/- StateBounds.lean -/
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.RelativeCalibration.State
open WindowPrice Spectral
open Real NumberField
open scoped Kronecker Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {R : Type} [Field R] [NumberField R] [Algebra R K] {s : Erdos364.Relative.Input R K} {q : ℕ} {A : Type}
variable [Fintype A] (S : State s q A)

theorem oldMarks_eq_sum :
    S.oldMarks =
      ∑ x : A, ∑ z : S.old x, ∑ i : Letter s.m, S.P.marker (x,i) z S.top := by
  unfold oldMarks Packet.markers
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => congrArg Multiset.sum
    (Multiset.map_univ (S.old x) (fun z => S.P.marker (x,i) z S.top)).symm

theorem oldMarks_pure : S.oldMarks.Pure := S.P.markers_pure _ _
theorem newMarks_pure : S.newMarks.Pure := S.P.markers_pure _ _
theorem marks_pure : S.marks.Pure := (Test.all_add ..).mpr ⟨S.oldMarks_pure,S.newMarks_pure⟩

theorem taps_taps (a : Act K s.m) : (S.taps a).Taps := S.P.taps_taps _ _ _
theorem reserve_taps (a : Act K s.m) (m : ℕ) (H : ℝ) :
    (S.reserve a m H).Taps := S.P.taps_taps _ _ _

/-- Change normalization. -/
theorem sum_eq_denom (f : A → ℝ) :
    (∑ x, S.P.angle.ω * q * f x) = S.denom * 𝔼 x, f x := by
  rw [← Finset.mul_sum, ← Fintype.card_mul_expect, ← mul_assoc]
  rfl

theorem h_nonneg : 0 ≤ S.h :=
  Finset.expect_nonneg fun _ _ => Nat.cast_nonneg _

theorem width_nonneg : 0 ≤ S.width := Finset.expect_nonneg fun _ _ => Leaf.width_nonneg _

namespace Regular

variable {S} {g : Rate} {ε : ℝ} (hr : S.Regular g ε)
include hr

omit [Fintype A] in
theorem q_pos : 0 < q := (g.n_pos _).trans_le hr.q_lo
omit [Fintype A] in
theorem top_pos : 0 < S.top := hr.top ▸ g.r_pos _
theorem denom_pos [Nonempty A] : 0 < S.denom := S.denom_pos hr.q_pos

theorem h_le [Nonempty A] : S.h ≤ g.r 12000 := by
  apply Finset.expect_le Finset.univ_nonempty
  intro x _
  exact (Nat.cast_le.mpr (hr.count x)).trans_eq (g.cast_n _)

theorem avg_width_le [Nonempty A] : S.width ≤ g.r 510000 :=
  Finset.expect_le Finset.univ_nonempty fun _ _ => hr.width_le _

end Regular

end OAI.NumberTheory.Beal.RelativeCalibration.State
end

/- Calibrated.lean -/
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.RelativeCalibration
open WindowPrice Spectral
open NumberField OAI.NumberTheory.Transcendence.Arith Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {R : Type} [Field R] [NumberField R] [Algebra R K] {s : Erdos364.Relative.Input R K}

namespace State

variable {q : ℕ} {A : Type} [Fintype A] (S : State s q A)

/-- System-normalized cost. -/
def cost (C : TestPrice K) (T : Test K S.P.env) : ℝ :=
  C.cost T / S.denom

theorem cost_aff (T : Test K S.P.env) : TestPrice.Aff (fun C => S.cost C T) :=
  (TestPrice.Aff.cost T).div_const _

/-- Pure move on X only, with both sets of markers. -/
def pureTest (U t : ℝ) : Test K S.P.env :=
  S.marks + S.taps (.pure s U t)

/-- Mixed move with both sets of markers. -/
def mixTest (U t : ℝ) (v : FinPlace K) : Test K S.P.env :=
  S.marks + S.taps (.mix s U t v)

/--
Good snapshot for common cipher depth increment U and flag depth increment
t, with accuracy ε. Two comparisons use the pure move as an anchor,
the other two crudely show the markers are contributing close to their
nominal price (used for recession). Finally the basal state is supplied a
sharp reserve.
-/
structure Good (C : TestPrice K) (U t : ℝ) (small : Finset (FinPlace K))
    (g : Rate) (ε : ℝ) (m : ℕ) : Prop extends S.Regular g ε where
  pure :
    S.cost C (S.pureTest U (t - s.window.width/2)) ≤
      S.cost C (S.pureTest U t) -
        (s.window.width / 2) * (2 * S.b - Module.finrank ℚ K * (s.flatJ + s.window.len)) + ε
  mixed (v) : v ∈ small →
    S.cost C (S.mixTest U t v) ≤
      S.cost C (S.pureTest U t) +
        Module.finrank ℚ K * (s.window.len * t + (s.flag v).w * s.flatS v) + ε
  pureBare :
    S.cost C (S.taps (.pure s U t)) ≤
      S.cost C (S.pureTest U t) - S.budget + g.r 40000
  mixedBare (v) : v ∈ small →
    S.cost C (S.taps (.mix s U t v)) ≤
      S.cost C (S.pureTest U t) - S.budget + g.r 40000
  sharp :
    S.cost C (S.oldMarks + S.taps .idle) +
        S.resCost .idle m (g.r 500000) ≤
      S.cost C (S.oldMarks + S.taps .idle + S.reserve .idle m (g.r 500000)) + ε

end State

/--
Entropy calibration at input s. This is all we'll need about the
packet construction in the last step of spectral synthesis.
-/
def Calibrated (s : Erdos364.Relative.Input R K) (C : TestPrice K) : Prop :=
  ∀ (U t : ℝ), s.window.width < t → t < U →
  (∀ v, (s.flag v).w / 2 < t) →
  (∀ v, t + (s.flag v).w / 2 < U) →
  ∀ (small : Finset (FinPlace K)) (M : ℕ), 0 < M →
  ∀ᶠ r : Rate in atTop, ∀ᶠ g : Rate in atTop,
    ∃ (q : ℕ) (A : Type) (_ : Fintype A) (_ : Nonempty A)
      (S : State s q A) (m : ℕ),
      0 < m ∧ M ∣ m ∧ S.Good C U t small g (r.r (-500)) m

end OAI.NumberTheory.Beal.RelativeCalibration
end
