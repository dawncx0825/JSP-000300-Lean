import RelativeJetLaws

/-! Uniform packet widths. With this choice there is no D term in either
the graph or the target. This is a separate analytic statement, distinct
from the scaled one used in the paper. -/
noncomputable section
namespace Erdos364.Relative
open NumberField Real OAI.NumberTheory.Transcendence.Arith
open scoped Matrix Classical BigOperators
namespace Input
variable {R K : Type} [Field R] [NumberField R] [Field K] [NumberField K] [Algebra R K]
    (s : Input R K)

def flatXi (σ : K →+* ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let T := s.L.map fun x => σ x
  1 + Tᴴ * T

def flatJ : ℝ := 𝔼 σ : K →+* ℂ, log ‖(s.flatXi σ).det‖ / 2

def flatS (v : FinPlace K) : ℝ :=
  𝔼 σ : K →+* ℂ, (s.flag v).fee σ (s.flatXi σ)

def FlatBound : Prop :=
  ∑ᶠ v, v.place.weight *
    ((s.flag v).psi + 2*s.window.width*s.δ v - 2*(s.flag v).w*s.flatS v) ≤
      s.window.width*(s.flatJ + s.window.len + log 12 + 4*Score.theta)
end Input

def FlatInequality : Prop :=
  ∀ {R K : Type} [Field R] [NumberField R] [Field K] [NumberField K] [Algebra R K]
    [IsGalois ℚ K] [IsTotallyComplex K] [IsGalois R K] (s : Input R K), s.FlatBound

end Erdos364.Relative
