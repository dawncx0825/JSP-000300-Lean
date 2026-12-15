/-
Adapted from OpenAI math d8a83e95 under Apache 2.0.
OAI/NumberTheory/Beal/Calibration modules: Primed PrimedEval Polar.
Modified for a quadratic base and uniform packet widths.
-/
import FlatInput
import CalState
import OAI.NumberTheory.Beal.WindowPrice.Read
import OAI.NumberTheory.Beal.SectorTap.Exact

open Erdos364.Relative (absAut)

/- Primed.lean -/
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.RelativeCalibration

open WindowPrice Spectral Matrix NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Kronecker Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {R : Type} [Field R] [NumberField R] [Algebra R K]

section Forms

variable (s : Erdos364.Relative.Input R K) {M : Type*} [AddCommGroup M]

def cipherVal [Module (𝓞 K) M] (x : Coord s.m → M) (i : XCoord s.m) : M :=
  x (.inl i) - ∑ j, s.L i j • x (.inr j)

def flagVal [Module (𝓞 K) M] (v : FinPlace K) (x : Coord s.m → M) (i : Fin 2) : M :=
  ∑ j, RingOfIntegers.mapRingHom (algebraMap R K) ((s.flag v).mat i j) • x (.inr j)

theorem cipher_mulVec (x : Coord s.m → 𝓞 K) :
    cipher s *ᵥ x = Sum.elim (cipherVal s x) (fun i => x (.inr i)) := by
  rw [cipher, fromBlocks_mulVec, one_mulVec, one_mulVec, zero_mulVec, zero_add, neg_mulVec,
    ← sub_eq_add_neg]
  rfl

theorem cipherFlag_mulVec (v : FinPlace K) (x : Coord s.m → 𝓞 K) :
    cipherFlag s v *ᵥ x = Sum.elim (cipherVal s x) (flagVal s v x) := by
  rw [cipherFlag, fromBlocks_mulVec, one_mulVec, zero_mulVec, zero_add, neg_mulVec,
    ← sub_eq_add_neg]
  refine congrArg (Sum.elim (cipherVal s x)) (funext fun i => ?_)
  simp [mulVec, dotProduct, flagVal]

end Forms

namespace State

variable {s : Erdos364.Relative.Input R K} {q : ℕ} {A : Type} [Fintype A] (S : State s q A)

/-- Vector of primed outputs. -/
def primed (j : A × Fin q) (x : S.P.Assign) (i : Letter s.m) : 𝓞 K :=
  ∑ x', S.B j.1 x' * S.P.out (x', i) j.2 x

def X (j : A × Fin q) (x : S.P.Assign) (i : Coord s.m) : 𝓞 K :=
  S.primed j x (.inl i)

def Z (j : A × Fin q) (x : S.P.Assign) (i : Coord s.m) : 𝓞 K :=
  S.primed j x (.inr i)

/-- Primed outputs in move basis. -/
def resp (a : Act K s.m) (j : A × Fin q) (x : S.P.Assign) : Letter s.m → 𝓞 K :=
  a.mat *ᵥ S.primed j x

/-- Ask for one tap on a signal in the angle, focused on the middle. -/
def ask (f : S.P.Assign → 𝓞 K) (h : ℝ) (m : ℕ := 0) : Test K S.P.env :=
  Test.tap ⟨S.P.angle.cut, f, S.P.typed _, m⟩ h

theorem ask_taps (f : S.P.Assign → 𝓞 K) (h : ℝ) (m : ℕ) : (S.ask f h m).Taps := by
  simp [ask, Test.Taps]

@[simp] theorem scale_ask (f : S.P.Assign → 𝓞 K) (h : ℝ) (m : ℕ) (b : ℝ) :
    (S.ask f h m).scale b = S.ask f (b*h) m := Test.scale_run ..

theorem row_eq_resp (a : Act K s.m) (j : A × Fin q) (x : S.P.Assign) (i : Letter s.m) :
    S.P.row ((S.B ⊗ₖ a.mat) (j.1,i)) j.2 x = S.resp a j x i := by
  rw [Packet.row, Fintype.sum_prod_type_right]
  simp only [kroneckerMap_apply, resp, mulVec, dotProduct, primed, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun x' _ => by
    rw [mul_comm (S.B _ _), mul_assoc]

theorem packet_taps_eq (a : Act K s.m) (h : A × Letter s.m → ℝ) (m : ℕ) :
    S.P.taps (S.B ⊗ₖ a.mat) h m =
      ∑ j : A × Fin q, ∑ i, S.ask (fun x => S.resp a j x i) (h (j.1,i)) m := by
  rw [Packet.taps, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold Packet.tap
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [← S.row_eq_resp]
  rfl

theorem taps_eq (a : Act K s.m) :
    S.taps a = ∑ j : A × Fin q, ∑ i, S.ask (fun x => S.resp a j x i) (S.d j.1 + a.h i) :=
  S.packet_taps_eq ..

theorem reserve_eq (a : Act K s.m) (m : ℕ) (H : ℝ) :
    S.reserve a m H = ∑ j : A × Fin q, ∑ i, S.ask (fun x => S.resp a j x i) H m :=
  S.packet_taps_eq ..

section
variable (j : A × Fin q) (x : S.P.Assign)

theorem resp_idle : S.resp .idle j x = S.primed j x := one_mulVec _

theorem resp_xOnly (M : Matrix (Coord s.m) (Coord s.m) (𝓞 K))
    (h : Coord s.m → ℝ) :
    S.resp (.xOnly M h) j x = Sum.elim (M *ᵥ S.X j x) (S.Z j x) := by
  simp only [resp, Act.xOnly, fromBlocks_mulVec, zero_mulVec, one_mulVec, add_zero, zero_add]
  rfl

theorem resp_pure (U t : ℝ) :
    S.resp (.pure s U t) j x =
      Sum.elim
        (Sum.elim (cipherVal s (S.X j x)) (fun i => S.X j x (.inr i)))
        (S.Z j x) := by
  rw [Act.pure, resp_xOnly, cipher_mulVec]

theorem resp_mix (U t : ℝ) (v : FinPlace K) :
    S.resp (.mix s U t v) j x =
      Sum.elim
        (Sum.elim
          (cipherVal s (S.X j x + S.Z j x))
          (flagVal s v (S.X j x + S.Z j x)))
        (S.Z j x) := by
  simp only [resp, Act.mix, fromBlocks_mulVec, zero_mulVec, one_mulVec, zero_add]
  rw [← mulVec_add, cipherFlag_mulVec]
  rfl

end

/-- Convert from system-normalized price. -/
theorem sum_j_denom (f : A → ℝ) :
    (∑ j : A × Fin q, S.P.angle.ω * f j.1) = S.denom * 𝔼 x, f x := by
  rw [← S.sum_eq_denom, Fintype.sum_prod_type]
  simp [mul_assoc, mul_left_comm S.P.angle.ω]

theorem sum_j_const [Nonempty A] (c : ℝ) :
    (∑ _ : A × Fin q, S.P.angle.ω * c) = S.denom * c := by
  simpa only [Finset.expect_const Finset.univ_nonempty] using S.sum_j_denom (fun _ => c)

theorem denom_mul_resCost (a : Act K s.m) (m : ℕ) (H : ℝ) :
    S.denom * S.resCost a m H =
      ∑ j : A × Fin q, ∑ i,
        S.P.angle.ω * ((H - (S.d j.1 + a.h i)) * (Module.finrank ℚ K * Real.log m)) := by
  rw [resCost, ← sum_j_denom]
  simp only [Finset.mul_sum]

end State
end OAI.NumberTheory.Beal.RelativeCalibration
end

/- PrimedEval.lean -/
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.RelativeCalibration.State

open WindowPrice ProbeCalculus Spectral Matrix NumberField OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {R : Type} [Field R] [NumberField R] [Algebra R K]
variable {s : Erdos364.Relative.Input R K} {q : ℕ} {A : Type} [Fintype A] {S : State s q A}
variable {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ} {W : World L.series}
variable {x : W.Val (fun _ => S.P.Assign)} {m : ℕ} {a : Act K s.m} {H : ℝ}

theorem sees_ask {f : S.P.Assign → 𝓞 K} :
    W.Sees ((S.ask f H m).read L) x ↔ W.Assigns (fun _ => S.P.env) x ∧
      W.HasTapMod S.P.angle.cut H m (fun i w => f (x i w)) := by
  rw [ask, Test.read_tap]
  exact World.sees_tapMod (S.P.typed f)

theorem sees_taps :
    W.Sees ((S.taps a).read L) x ↔ W.Assigns (fun _ => S.P.env) x ∧
      ∀ j i, W.HasTapMod S.P.angle.cut (S.d j.1 + a.h i) 0
        (fun n w => S.resp a j (x n w) i) := by
  rw [taps_eq, Test.read_sum, World.sees_finset_sup, and_congr_right_iff]
  intro hx
  simp only [Finset.mem_univ, forall_true_left, Test.read_sum, World.sees_finset_sup,
    sees_ask, hx, true_and]

theorem sees_reserve :
    W.Sees ((S.reserve a m H).read L) x ↔ W.Assigns (fun _ => S.P.env) x ∧
      ∀ j i, W.HasTapMod S.P.angle.cut H m (fun n w => S.resp a j (x n w) i) := by
  rw [reserve_eq, Test.read_sum, World.sees_finset_sup, and_congr_right_iff]
  intro hx
  simp only [Finset.mem_univ, forall_true_left, Test.read_sum, World.sees_finset_sup,
    sees_ask, hx, true_and]

end OAI.NumberTheory.Beal.RelativeCalibration.State
end

/- Polar.lean -/
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.RelativeCalibration
open Matrix NumberField Real
open Spectral OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [NumberField K] {R : Type} [Field R] [NumberField R] [Algebra R K]
open WindowPrice

/-- Price of an unmarked move (retaining older marks) including a reserve,
minus capacity budget for that reserve. -/
def State.resNet {s : Erdos364.Relative.Input R K} {q : ℕ} {A : Type} [Fintype A]
    (S : State s q A) (C : TestPrice K) (a : Act K s.m) (m : ℕ) (H : ℝ) : ℝ :=
  S.cost C (S.oldMarks + S.taps a + S.reserve a m H) - S.resCost a m H

def Polar (s : Erdos364.Relative.Input R K) (C : TestPrice K) : Prop :=
  ∀ {q : ℕ} [NeZero q] {A : Type} [Fintype A] [Nonempty A]
    (S : State s q A) (U t : ℝ) (T : Trans s) (m M : ℕ) (H : ℝ),
    0 ≤ t → t ≤ U → (∀ x, S.d x + U ≤ H) → M ≠ 0 → m * T.N ∣ M →
    2 * S.resNet C .idle M H + (U-t) * 2 * Module.finrank ℚ K * log T.N ≤
      S.resNet C (.pure s U t) m H + S.cost C (S.oldMarks + S.taps (.neg s U t T))

end OAI.NumberTheory.Beal.RelativeCalibration
end
