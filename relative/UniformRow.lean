/- Uniform-width specialization for the relative calibration. -/
import QuadraticBridge
import FlatInput
import UniformPoint

namespace Erdos364.Relative
open NumberField Matrix OAI.NumberTheory.Transcendence.Arith ArchRoot CoverField
open Stability Quadratic Real Finset
open scoped ComplexConjugate BigOperators Classical
noncomputable section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
lemma uniform_conjugate (A : Input F E) (σ : E →+* ℂ) :
    A.flatXi (ComplexEmbedding.conjugate σ) = (A.flatXi σ)ᵀ := by
  let T := A.L.map fun x => σ x
  have he (x : E) : ComplexEmbedding.conjugate σ x = star (σ x) := rfl
  have ht : (A.L.map fun x => ComplexEmbedding.conjugate σ (x:E)) = Tᴴᵀ := by
    ext i j : 1
    exact he _
  rw [Input.flatXi,Input.flatXi,ht,transpose_add,transpose_one,transpose_mul]
  change _ + ((Tᴴᵀ)ᴴ * Tᴴᵀ) = _ + (Tᵀ * Tᴴᵀ)
  congr 2
  ext i j : 1
  simp

lemma uniform_cost_conjugate (A : Input F E) (σ : E →+* ℂ) :
    ‖(A.flatXi (ComplexEmbedding.conjugate σ)).det‖ = ‖(A.flatXi σ).det‖ := by
  rw [uniform_conjugate,det_transpose]

lemma uniform_fee_conjugate (A : Input F E) (v : FinPlace E) (σ : E →+* ℂ) :
    (A.flag v).fee (ComplexEmbedding.conjugate σ) (A.flatXi (ComplexEmbedding.conjugate σ)) =
    (A.flag v).fee σ (A.flatXi σ) := by
  let a := fun i => σ ((A.flag v).α E i)
  have he : (fun i => ComplexEmbedding.conjugate σ ((A.flag v).α E i)) = star a := rfl
  unfold Flag.fee
  rw [uniform_conjugate,det_transpose,he]
  dsimp only
  rw [star_star,← transpose_nonsing_inv,vecMul_transpose,dotProduct_comm,
    dotProduct_mulVec]


section
variable {F E K : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Field K] [NumberField K] [Algebra F E] [Algebra E K]
  {ζ z I : K} {r : 𝓞 F} {q a : E} {n : ℕ}

def uniformXi (F : Type) [Field F] [NumberField F] [Algebra F E]
    (a q : E) (σ : E →+* ℂ) :=
  xi (fun τ : Gal(E/F) => σ (τ a)) (fun τ => σ (τ (a*q))) 0

theorem make_uniform (h : Triple n) (hr : r^2=3) (hF : Module.finrank ℚ F=2)
    (hk : 2 ≤ Module.finrank F E)
    (hz : ζ^2-algebraMap E K (algebraMap F E (r:F))*ζ+1=0)
    (i : FinitePlace E → Fin 12)
    (hlocal : ∀ v, (localFlag h r hr q i v).Fits r v ![a,a*q])
    (hs : 9.69 < rho (active E n h.big) (weight n) i)
    (ha : a ≠ 0) (ha' : IsIntegral ℤ a) (hb : IsIntegral ℤ (a*q))
    (hrank : ∃ τ : Gal(E/F), a*τ (a*q) ≠ a*q*τ a) :
    ∃ A : Input F E, A.flag = localFlag h r hr q i ∧ (A.x 0:E) = a ∧
      (A.x 1:E) = a*q ∧ ∀ σ, A.flatXi σ = uniformXi F a q σ := by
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
  change 1 + Tᴴ * T = _
  have hT : Tᴴ * T = ∑ τ : Gal(E/F), outer (σ (τ a)) (σ (τ (a*q))) :=
    rows_product (F:=F) x σ
  rw [hT]
  simp only [uniformXi, xi, neg_zero, Real.exp_zero, Complex.ofReal_one, one_smul]


end
section
variable {K : Type} [Field K] [NumberField K] {r ζ z I q : K} {n : ℕ}

theorem uniform_places [IsGalois (base r) (point r q)]
    (a : point r q) (v : InfinitePlace (point r q)) :
    uniformXi (base r) a (generator r q) v.embedding = uniformRaw a v := by
  let _ := baseEmbedding v
  let σ : point r q →ₐ[base r] ℂ := { v.embedding with commutes' := fun _ => rfl }
  have hh := Equiv.sum_comp (complexSlots σ)
    (fun τ : Fibre r q => outer (τ a) (τ (a*generator r q)))
  unfold uniformXi uniformRaw xi
  exact congrArg (fun M => 1 + (exp (-(0:ℝ)):ℂ) • M) hh

theorem uniform_point_cost [IsGalois (base r) (point r (Orbit.coord r ζ z))]
    (h : Triple n) (hr : r^2=3)
    (hi : I^2 = -1) (he : z^12-1=2*I*n*z^6) (hI : I=2*ζ-r) :
    let q := Orbit.coord r ζ z
    let E := point r q
    ∀ (a : E), a ≠ 0 → ∀ (i : FinitePlace E → Fin 12) (A : Input (base r) E),
    (∀ σ, A.flatXi σ = uniformXi (base r) a (generator r q) σ) →
    (∀ w, w.mathlib ∈ active E n h.big →
      (A.flag w).α E 0 = embed (rootAt_sq q hr) (basis (i w.mathlib)).x ∧
      (A.flag w).α E 1 = embed (rootAt_sq q hr) (basis (i w.mathlib)).y) →
    A.flatJ = uniformJ hr ζ a ∧ ∀ w, w.mathlib ∈ active E n h.big →
      A.flatS w = uniformFee hr ζ i a w.mathlib := by
  intro q E a ha i A hA hα
  have hx (v : InfinitePlace E) : A.flatXi v.embedding = uniformRaw a v :=
    (hA _).trans (uniform_places a v)
  constructor
  · symm
    apply avg_eq_expect_of_embedding
      (f:=fun v => volumeCost (uniformData hr ζ a v).1)
      (g:=fun σ => volumeCost (A.flatXi σ))
    · intro v
      rw [hx]
      exact (uniform_raw_costs h.big hr hi he hI a ha v).1.symm
    · intro σ
      rw [volumeCost,volumeCost,uniform_cost_conjugate]
  intro w hw
  symm
  apply avg_eq_expect_of_embedding
    (f:=fun v => flagCost (uniformData hr ζ a v).1 ((uniformData hr ζ a v).2 (i w.mathlib)))
    (g:=fun σ => (A.flag w).fee σ (A.flatXi σ)) _ (uniform_fee_conjugate A w)
  intro v
  rw [hx,← (uniform_raw_costs h.big hr hi he hI a ha v).2]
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
  change _ = log ‖(uniformRaw a v).det‖/4 + log ‖(b ᵥ* (uniformRaw a v)⁻¹) ⬝ᵥ star b‖/2
  ring


end
section
variable {n : ℕ} {r : 𝓞 F}
def Input.AtBound (A : Input F E) (θ : ℝ) : Prop :=
  ∑ᶠ v, v.place.weight *
    ((A.flag v).psi + 2*A.window.width*A.δ v - 2*(A.flag v).w*A.flatS v) ≤
      A.window.width*(A.flatJ + A.window.len + log 12 + 4*θ)

theorem transfer_at {θ : ℝ} (h : Triple n) (hr : r^2=3) (q : E) (i : FinitePlace E → Fin 12)
    (A : Input F E) (hflag : A.flag = localFlag h r hr q i)
    (x : E) (hx : (A.x 0:E) = x) (hy : (A.x 1:E) = x*q)
    (j : ℝ) (S : FinitePlace E → ℝ)
    (hj : A.flatJ = j) (hf : ∀ v, v.mathlib ∈ active E n h.big → A.flatS v = S v.mathlib)
    (s : Finset (FinitePlace E)) (hs : ∀ v, delta v x (x*q) ≠ 0 → v ∈ s)
    (hB : A.AtBound θ) :
    earnings E n + 2*(7/√3)*(∑ v ∈ s, delta v x (x*q)/degree E) - charge n h.big S ≤
      (7/√3)*((j - shift E) + log 8 + 4*log 8/degree E + log 12 + 4*θ) := by
  let t := s ∪ relevant E n
  let e : FinitePlace E ≃ FinPlace E := FinitePlace.equivHeightOneSpectrum
  let f := localFlag h r hr q i
  let g (v : FinPlace E) := v.place.weight *
    ((f v).psi + 2*band.width*A.δ v - 2*(f v).w*A.flatS v)
  have hm (w : FinitePlace E) : (e w).mathlib = w := e.symm_apply_apply _
  have he (v : FinPlace E) : v.place.weight * A.δ v = delta v.mathlib x (x*q)/degree E := by
    rw [Input.δ,hx,hy,delta_weight]
  have hw (v : FinPlace E) (hv : v.mathlib ∉ active E n h.big) : (f v).w = 0 :=
    (localFlag_inactive h hr q i v hv).1
  have hz (v : FinPlace E) (hv : v.mathlib ∉ t) : g v = 0 := by
    rw [show t = s ∪ relevant E n from rfl,mem_union,not_or] at hv
    have h0 := hw v (fun ha => hv.2 (active_relevant h ha))
    have h1 : net (f v) = 0 := net_support h hr q i v hv.2
    rw [net,h0,zero_mul,sub_zero] at h1
    have h2 := he v
    rw [not_ne_iff.mp (mt (hs _) hv.1),zero_div] at h2
    unfold g
    rw [h0,h1]
    linear_combination 2*band.width*h2
  have ht (w : FinitePlace E) :
      g (e w) = (e w).place.weight * net (f (e w)) + 2*band.width*(delta w x (x*q)/degree E)
        - (if w ∈ active E n h.big then weight n w*(2*S w-log 2) else 0) := by
    have he' := he (e w)
    rw [hm] at he'
    unfold g net
    rw [← he']
    split
    · rename_i ha
      have ha' : (e w).mathlib ∈ active E n h.big := by rwa [hm]
      have h1 : (e w).place.weight*(f (e w)).w = weight n w := by
        have hh := localFlag_weight h hr q i (e w) ha'
        rw [hm] at hh
        exact hh
      rw [hf _ ha',hm,← h1]
      ring
    · rename_i ha
      rw [hw _ (by rwa [hm])]
      ring
  have hc : t.filter (fun v => v ∈ active E n h.big) = active E n h.big := by
    ext w
    exact mem_filter.trans (and_iff_right_of_imp
      (fun hw => mem_union_right _ (active_relevant h hw)))
  have hd : (∑ v ∈ t, delta v x (x*q)/degree E) = ∑ v ∈ s, delta v x (x*q)/degree E := by
    symm
    exact sum_subset subset_union_left fun v _ hv => by rw [not_ne_iff.mp (mt (hs v) hv),zero_div]
  have hh : ∑ᶠ v, g v = earnings E n + 2*band.width*(∑ v ∈ s, delta v x (x*q)/degree E)
      - charge n h.big S := by
    rw [finsum_places g hz]
    change ∑ w ∈ t, g (e w) = _
    simp_rw [ht]
    rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_filter,hc,hd,
      net_sum h hr q i t subset_union_right]
    rfl
  rw [Input.AtBound,hflag] at hB
  simp only [Input.window] at hB
  rw [hh,hj,width,length] at hB
  unfold shift
  linarith only [hB]

theorem uniform_transfer (h : Triple n) (hr : r^2=3) (q : E) (i : FinitePlace E → Fin 12)
    (A : Input F E) (hflag : A.flag = localFlag h r hr q i)
    (x : E) (hx : (A.x 0:E) = x) (hy : (A.x 1:E) = x*q)
    (j : ℝ) (S : FinitePlace E → ℝ)
    (hj : A.flatJ = j) (hf : ∀ v, v.mathlib ∈ active E n h.big → A.flatS v = S v.mathlib)
    (s : Finset (FinitePlace E)) (hs : ∀ v, delta v x (x*q) ≠ 0 → v ∈ s)
    (hB : A.FlatBound) :
    earnings E n + 2*(7/√3)*(∑ v ∈ s, delta v x (x*q)/degree E) - charge n h.big S ≤
      (7/√3)*((j - shift E) + log 8 + 4*log 8/degree E + log 12 + 4*Score.theta) :=
  transfer_at (θ := Score.theta) h hr q i A hflag x hx hy j S hj hf s hs hB

end
end
end Erdos364.Relative
