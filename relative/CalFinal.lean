/-
Adapted from OpenAI math d8a83e95 under Apache 2.0.
OAI/NumberTheory/Beal/Calibration modules: Calibrate.
Modified for a quadratic base and uniform packet widths.
-/
import FlatInput
import OAI.NumberTheory.Beal.WindowPrice.System
import CalState
import OAI.NumberTheory.Beal.Cone.Costs
import OAI.NumberTheory.Beal.Bose
import OAI.NumberTheory.Beal.Profile.Rules
import OAI.NumberTheory.Beal.JetBounds.JetLaws
import CalSelect
import CalCosts
import CalPolar
import OAI.NumberTheory.Beal.Calibration.Sweep
import CalTaper
import OAI.NumberTheory.Beal.Width.Result
import OAI.NumberTheory.Beal.Segre
import OAI.NumberTheory.Beal.Degree.Segre

open Erdos364.Relative (absAut)

/- Calibrate.lean -/
noncomputable section
namespace OAI.NumberTheory.Beal.RelativeCalibration

theorem calibrate {K : Type} [Field K] [NumberField K] {R : Type} [Field R] [NumberField R] [Algebra R K] [IsGalois ℚ K] [IsGalois R K]
    [Cone.Costs] [Bose] [Profiles] [JetAPI K]
    (s : Erdos364.Relative.Input R K) (P : WindowPrice.System K) : Calibrated s P.C := by
  have : Degree.SegreTheory := Degree.segreTheory
  exact Tree.calibrate s P.C
    (Width.of_saturated P (fun Z h => Segre.saturated P Z h))
    (OAI.NumberTheory.Beal.Calibration.sweepUpper K P) (movesAPI s) (polar s P) (taper P s)

end OAI.NumberTheory.Beal.RelativeCalibration
end
