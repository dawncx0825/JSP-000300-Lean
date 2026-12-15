import JSP300.PointIndex
import JSP300.CoverFieldRatios
import JSP300.Sieve15
import JSP300.SieveBatchRun

namespace Erdos364.CoverField
open Real NumberField ArchRoot Stability Quadratic Finset Score
noncomputable section

/-- The relative spectral inequality needed here, specialized to the
projective point, evaluated local gains and normalized graph metrics. -/
def RelativeBound : Prop :=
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
    RowInequality h (generator r q) (jAt hr ζ) (feeAt hr ζ i)

theorem index_of_relative (hb : RelativeBound) : IndexEstimate := by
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
  exact row_limit h (rootAt_sq q hr) hu hint hineq (point_metric h hl hr hζ hi he hI i)

theorem conditional (hb : RelativeBound) (hc : Sieve.FineCensus 32736) :
    ¬ ∃ n : ℕ, Nat.Powerful n ∧ Nat.Powerful (n+1) ∧ Nat.Powerful (n+2) :=
  Sieve.conditional15 (comparison_of_index (index_of_relative hb)) (Sieve.Batch.restore hc)

end
end Erdos364.CoverField
