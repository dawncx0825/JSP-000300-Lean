/- Uniform-width specialization for the relative calibration. -/
import UniformRow

namespace Erdos364.CoverField
open Real NumberField ArchRoot Stability Quadratic Finset Score
noncomputable section
def UniformBound : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [IsTotallyComplex K]
    {n : ℕ} (h : Triple n), 27.4 ≤ log n →
  ∀ {r ζ I z : K} (hr : r^2=3), ζ^2-r*ζ+1=0 → I^2 = -1 →
    z^12-1=2*I*n*z^6 → I=2*ζ-r →
  let q := Orbit.coord r ζ z
  let E := point r q
  IsGalois ℚ E → IsTotallyComplex E → Module.finrank ℚ (base r) = 2 →
  2 ≤ Module.finrank (base r) E →
  ∀ i : FinitePlace E → Fin 12,
    (∀ v, projected (rootAt_sq q hr) (generator r q) n v (i v)) →
    9.69 < rho (active E n h.big) (weight n) i →
    RowInequality h (generator r q) (fun x => uniformJ hr ζ x - shift E) (uniformFee hr ζ i)

theorem index_of_uniform (hb : UniformBound) : IndexEstimate := by
  intro n h hl
  obtain ⟨K,f,nf,hg,hc,r,ζ,I,z,hr,hζ,hi,he,hI⟩ := exists_complex n
  let q := Orbit.coord r ζ z
  let E := point r q
  have hn := h.big
  have hk := point_lower hn hr hζ hi he
  have hk' := point_degree hn hζ hi he hI
  have hg' := point_galois (by omega : 0 < n) hr hζ hi he hI
  have hc' := point_complex hn hr hζ hi he
  obtain ⟨i,hp,_,hw,hs,_⟩ := projected_ready (q:=generator r q) h hl
    (rootAt_sq q hr) hr hζ hi he rfl rfl
  have hineq := hb h hl hr hζ hi he hI hg' hc' (base_degree hr) hk i hp hs
  obtain ⟨hu,hint⟩ := generator_form hn hr hζ hi he
  refine ⟨Module.finrank (base r) E,totalWeight E n h.big,hk,hk',hw,?_⟩
  exact row_limit h (rootAt_sq q hr) hu hint hineq (uniform_metric h hl hr hζ hi he hI i)



end
end Erdos364.CoverField

namespace Erdos364.Relative
open NumberField OAI.NumberTheory.Transcendence.Arith ArchRoot CoverField Matrix
open Stability Quadratic
open scoped Classical
noncomputable section
theorem uniform_bridge (spec : FlatInequality) : UniformBound := by
  intro K _ _ _ _ n h hl r ζ I z hr hζ hi he hI q E hg hc hF hk i hp hs a ha ha' hb s hsup
  let _ : IsGalois ℚ E := hg
  let _ : IsTotallyComplex E := hc
  let _ : IsGalois (base r) E := IsGalois.tower_top_of_isGalois ℚ (base r) E
  have h3 := integralRad_sq hr
  obtain ⟨A,hf,hx,hy,hM⟩ := make_uniform (F:=base r) (E:=E) (K:=K)
    (q:=generator r q) h h3 hF hk hζ i
      (fun v => localFlag_fits (q:=generator r q) h h3 i v hζ hi he rfl (hp _)
        (x:=![a,a*generator r q]) ha rfl) hs ha ha' hb (rank_row hk ha)
  have hα (v : FinPlace E) (hv : v.mathlib ∈ active E n h.big) :
      (A.flag v).α E 0 = embed (rootAt_sq q hr) (basis (i v.mathlib)).x ∧
      (A.flag v).α E 1 = embed (rootAt_sq q hr) (basis (i v.mathlib)).y := by
    rw [hf]
    exact localFlag_alpha h h3 (generator r q) i v hv (rootAt_sq q hr)
  obtain ⟨hj,hS⟩ := uniform_point_cost h hr hi he hI a ha i A hM hα
  exact uniform_transfer h h3 (generator r q) i A hf a hx hy _ _ hj hS s hsup (spec A)

theorem uniform_conditional (spec : FlatInequality) (hc : Sieve.FineCensus 32736) :
    ¬ ∃ n : ℕ, Nat.Powerful n ∧ Nat.Powerful (n+1) ∧ Nat.Powerful (n+2) :=
  Sieve.conditional15 (comparison_of_index (index_of_uniform (uniform_bridge spec))) (Sieve.Batch.restore hc)


end
end Erdos364.Relative
