import JSP300.PointMetric
import QuadraticRows
import QuadraticStable
import CoverFlags

namespace Erdos364.Relative
open NumberField OAI.NumberTheory.Transcendence.Arith ArchRoot CoverField Matrix
open Stability Quadratic
open scoped Classical
noncomputable section

variable {F E K : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Field K] [NumberField K] [Algebra F E] [Algebra E K]
  {ζ z I : K} {r : 𝓞 F} {q a : E} {n : ℕ}

def rawXi (F : Type) [Field F] [NumberField F] [Algebra F E]
    (a q : E) (σ : E →+* ℂ) :=
  xi (fun τ : Gal(E/F) => σ (τ a)) (fun τ => σ (τ (a*q))) (shift E)

theorem make_input (h : Triple n) (hr : r^2=3) (hF : Module.finrank ℚ F=2)
    (hk : 2 ≤ Module.finrank F E)
    (hz : ζ^2-algebraMap E K (algebraMap F E (r:F))*ζ+1=0)
    (i : FinitePlace E → Fin 12)
    (hlocal : ∀ v, (localFlag h r hr q i v).Fits r v ![a,a*q])
    (hs : 9.69 < rho (active E n h.big) (weight n) i)
    (ha : a ≠ 0) (ha' : IsIntegral ℤ a) (hb : IsIntegral ℤ (a*q))
    (hrank : ∃ τ : Gal(E/F), a*τ (a*q) ≠ a*q*τ a) :
    ∃ A : Input F E, A.flag = localFlag h r hr q i ∧ (A.x 0:E) = a ∧
      (A.x 1:E) = a*q ∧ ∀ σ, A.Xi σ = rawXi F a q σ := by
  let x : Fin 2 → 𝓞 E := ![⟨a,ha'⟩,⟨a*q,hb⟩]
  have hx : x ≠ 0 := fun h => ha (congrArg (fun f : Fin 2 → 𝓞 E => (f 0 : E)) h)
  let f := localFlag h r hr q i
  have hfit (v : FinPlace E) : (f v).Fits r v (fun j => x j) :=
    by
      have heq : (fun j => (x j:E)) = ![a,a*q] := by funext j; fin_cases j <;> rfl
      rw [heq]
      exact hlocal v
  have h3 : (algebraMap E K (algebraMap F E (r:F)))^2=3 := by
    rw [← map_pow,order_sq hr,map_ofNat]
  have hstable : Stable f := stable_of_weight h (order_sq hr) h3 rfl hz i hs f
    (fun v hv => (localFlag_inactive h hr q i v hv).1)
    (localFlag_weight h hr q i) (fun v hv => localFlag_alpha h hr q i v hv (order_sq hr))
  let A := pack r hr hF hk x hx hrank f hfit hstable (localFlag_finite h hr q i)
  refine ⟨A,rfl,rfl,rfl,fun σ => ?_⟩
  let T := (allRows F x).map fun u => σ u
  change 1 + (Real.exp (-Input.D E):ℂ) • (Tᴴ * T) = _
  have hD : Input.D E = shift E := by rw [Input.D,length]; rfl
  have hT : Tᴴ * T = ∑ τ : Gal(E/F), outer (σ (τ a)) (σ (τ (a*q))) :=
    rows_product (F:=F) x σ
  rw [hD,hT]
  rfl

end
end Erdos364.Relative
