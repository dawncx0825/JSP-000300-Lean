import QuadraticActual
import QuadraticConjugate
import JSP300.PointRaw
import JSP300.PlaceAverage

namespace Erdos364.Relative
open NumberField OAI.NumberTheory.Transcendence.Arith ArchRoot CoverField Matrix
open Stability Quadratic Real
open scoped Classical BigOperators
noncomputable section

variable {K : Type} [Field K] [NumberField K] {r ζ z I q : K} {n : ℕ}

theorem raw_places [IsGalois (base r) (point r q)]
    (a : point r q) (v : InfinitePlace (point r q)) :
    rawXi (base r) a (generator r q) v.embedding = rawAt a v := by
  let _ := baseEmbedding v
  let σ : point r q →ₐ[base r] ℂ := { v.embedding with commutes' := fun _ => rfl }
  have hh := Equiv.sum_comp (complexSlots σ)
    (fun τ : Fibre r q => outer (τ a) (τ (a*generator r q)))
  unfold rawXi rawAt xi
  exact congrArg (fun M => 1 + (exp (-shift (point r q)):ℂ) • M) hh

theorem point_cost [IsGalois (base r) (point r (Orbit.coord r ζ z))]
    (h : Triple n) (hr : r^2=3)
    (hi : I^2 = -1) (he : z^12-1=2*I*n*z^6) (hI : I=2*ζ-r) :
    let q := Orbit.coord r ζ z
    let E := point r q
    ∀ (a : E), a ≠ 0 → ∀ (i : FinitePlace E → Fin 12) (A : Input (base r) E),
    (∀ σ, A.Xi σ = rawXi (base r) a (generator r q) σ) →
    (∀ w, w.mathlib ∈ active E n h.big →
      (A.flag w).α E 0 = embed (rootAt_sq q hr) (basis (i w.mathlib)).x ∧
      (A.flag w).α E 1 = embed (rootAt_sq q hr) (basis (i w.mathlib)).y) →
    A.j = jAt hr ζ a ∧ ∀ w, w.mathlib ∈ active E n h.big →
      A.S w = feeAt hr ζ i a w.mathlib := by
  intro q E a ha i A hA hα
  have hx (v : InfinitePlace E) : A.Xi v.embedding = rawAt a v :=
    (hA _).trans (raw_places a v)
  constructor
  · symm
    apply avg_eq_expect_of_embedding
      (f:=fun v => volumeCost (dataAt hr ζ a v).1)
      (g:=fun σ => volumeCost (A.Xi σ))
    · intro v
      rw [hx]
      exact (raw_costs h.big hr hi he hI a ha v).1.symm
    · intro σ
      rw [volumeCost,volumeCost,cost_conjugate]
  intro w hw
  symm
  apply avg_eq_expect_of_embedding
    (f:=fun v => flagCost (dataAt hr ζ a v).1 ((dataAt hr ζ a v).2 (i w.mathlib)))
    (g:=fun σ => (A.flag w).fee σ (A.Xi σ)) _ (fee_conjugate A w)
  intro v
  rw [hx,← (raw_costs h.big hr hi he hI a ha v).2]
  let b := fun j => v.embedding ((A.flag w).α E j)
  have hb : rawFlag hr v (i w.mathlib) = star b := by
    have hb' : b = ![v.embedding (embed (rootAt_sq q hr) (basis (i w.mathlib)).x),
      v.embedding (embed (rootAt_sq q hr) (basis (i w.mathlib)).y)] := by
      funext j
      unfold b
      fin_cases j
      · exact congrArg v.embedding (hα w hw).1
      · exact congrArg v.embedding (hα w hw).2
    rw [hb']
    rfl
  rw [hb,flagCost,volumeCost,star_star,dotProduct_mulVec]
  change _ = log ‖(rawAt a v).det‖/4 + log ‖(b ᵥ* (rawAt a v)⁻¹) ⬝ᵥ star b‖/2
  ring

end
end Erdos364.Relative
