/-
Adapted from OpenAI math d8a83e95 under Apache 2.0.
OAI/NumberTheory/Beal/SpectralBound/Inequality.lean.
Use the relative jet rules and restrict the prime sums to the classes for the base.
-/
import SpecWarm
import SpecGlobal
import CalFinal
import NeutralSubstitution
import RelativeLocalJets
import OAI.NumberTheory.Beal.Cone
import OAI.NumberTheory.Beal.Bose.Existence
import OAI.NumberTheory.Beal.Gauss.Existence
import OAI.NumberTheory.Beal.Profile.Existence
import OAI.NumberTheory.Beal.Degree.Penalty
import OAI.NumberTheory.Beal.Sensor.Main
import OAI.NumberTheory.Beal.WindowPrice.Existence
import OAI.NumberTheory.Beal.PrimeEstimate.Main

set_option autoImplicit false
namespace Erdos364.Relative
open OAI.NumberTheory.Beal

def TargetInequality : Prop :=
  ∀ {R K : Type} [Field R] [NumberField R] [Field K] [NumberField K] [Algebra R K]
    [IsGalois ℚ K] [NumberField.IsTotallyComplex K] [IsGalois R K] (s : Input R K),
      RelativeBound.targetL s ≤ RelativeBound.targetR s

theorem target_of_primes (h₁ : PrimeResult split12) (h₂ : PrimeResult inert12) :
    TargetInequality := by
  intro R K _ _ _ _ _ _ _ _ s
  have := Cone.costs
  have := bose
  have := univBose
  have := profiles
  have := Degree.penaltyTheory
  obtain ⟨P⟩ := WindowPrice.from_inputs Gauss.existence WindowPrice.sensorFormula K
  have := local_jets R K
  have h := RelativeBound.source P s (Neutral.rule PrimeEstimate.result h₁ h₂ P s)
  exact RelativeBound.target_bound PrimeEstimate.result h₁ h₂ h (RelativeCalibration.calibrate s P)

theorem uniform_of_primes (h₁ : PrimeResult split12) (h₂ : PrimeResult inert12) :
    FlatInequality := by
  intro R K _ _ _ _ _ _ _ _ s
  exact RelativeBound.flat_of_target s (target_of_primes h₁ h₂ s)

end Erdos364.Relative
