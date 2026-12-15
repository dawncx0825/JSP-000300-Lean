import UniformBridge
import SharpConstant
import SpecDisc

namespace Erdos364.Stability
open NumberField Real Finset Score ArchRoot
open scoped Classical
noncomputable section
variable {E : Type*} [Field E] [NumberField E] {n k : ℕ} {r q : E}

theorem sharp_limit (θ : ℝ) (h : Triple n) (hr : r^2=3) (hu : form r q ≠ 0)
    (hint : IsIntegral ℤ (form r q)⁻¹) {j : E → ℝ} {S : E → FinitePlace E → ℝ}
    (ineq : RowInequality h q (fun x => j x + 4*θ - 4*theta) S) (metric : MetricEstimate h k r q j S) :
    total n ≤ (7/√3)*(2*splitHeight n + log ((k:ℝ)/2) + log 8 + log 12 + 4*θ)
      + 2*allowance n k*totalWeight E n h.big := by
  have hw : 0 ≤ totalWeight E n h.big :=
    sum_nonneg fun v hv => (mass_pos h hv).le.trans (stable_weight h hv).1
  have hc : 0 < 5*(7/√3)+6*totalWeight E n h.big := by positivity
  apply le_of_forall_sub_le
  intro d hd
  let ε := d/(5*(7/√3)+6*totalWeight E n h.big)
  have hε : 0 < ε := div_pos hd hc
  obtain ⟨B,hB⟩ := metric ε hε
  obtain ⟨a,L,ha,ha1,ha2,hL,hbal,hfin⟩ := balanced_row n hr hu hint hε B
  obtain ⟨hj,hs⟩ := hB a L ha hL hbal
  have hfee := charge_le h (S a) hs
  let s := places a ha ∪ places (form r q) hu
  have ht := ineq a ha ha1 ha2 s (row_support hr hu hint ha)
  rw [earnings_eq E h] at ht
  have hR : 0 ≤ (7:ℝ)/√3 := by positivity
  have hd' : ε*(5*(7/√3)+6*totalWeight E n h.big) = d := div_mul_cancel₀ _ hc.ne'
  linarith only [ht,hfee,hd',mul_le_mul_of_nonneg_left hj hR,
    mul_le_mul_of_nonneg_left (hfin s subset_union_left subset_union_right) hR]

end
end Erdos364.Stability

namespace Erdos364.Relative
open NumberField Real OAI.NumberTheory.Transcendence.Arith ArchRoot CoverField Matrix
open Stability Quadratic OAI.NumberTheory.Beal.RelativeBound OAI.NumberTheory.Beal.Weighted
open scoped Classical
noncomputable section

theorem exact_flat {R K : Type} [Field R] [NumberField R] [Field K] [NumberField K]
    [Algebra R K] (s : Input R K) (h : targetL s ≤ targetR s) :
    s.AtBound (OAI.NumberTheory.Beal.Spectral.theta band) := by
  have hk : (0:ℝ) < Module.finrank R K := Nat.cast_pos.mpr Module.finrank_pos
  change wsum (summand s) ≤ _
  apply le_of_mul_le_mul_left _ hk
  unfold targetL targetR at h
  rw [degree_twice s] at h
  simp only [Input.window] at h ⊢
  linear_combination h

def ExactInput : Prop :=
  ∀ {R K : Type} [Field R] [NumberField R] [Field K] [NumberField K] [Algebra R K]
    [IsGalois ℚ K] [IsTotallyComplex K] [IsGalois R K] (s : Input R K),
      targetL s ≤ targetR s

def SharpRows : Prop :=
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
    RowInequality h (generator r q) (fun x => uniformJ hr ζ x - shift E + 4*OAI.NumberTheory.Beal.Spectral.theta band - 4*Score.theta) (uniformFee hr ζ i)

theorem sharp_rows (spec : ExactInput) : SharpRows := by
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
  have hcost := transfer_at h h3 (generator r q) i A hf a hx hy _ _ hj hS s hsup
    (exact_flat A (spec A))
  linarith only [hcost]

theorem sharp_index (spec : ExactInput) : SharpIndex := by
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
  obtain ⟨hu,hint⟩ := generator_form hn hr hζ hi he
  refine ⟨Module.finrank (base r) E,totalWeight E n h.big,hk,hk',hw,?_⟩
  exact sharp_limit _ h (rootAt_sq q hr) hu hint
    (sharp_rows spec h hl hr hζ hi he hI hg' hc' (base_degree hr) hk i hp hs)
    (uniform_metric h hl hr hζ hi he hI i)

end
end Erdos364.Relative
