import QuadraticSum
import JSP300.RowLimit

namespace Erdos364.Relative
open NumberField OAI.NumberTheory.Transcendence.Arith
open Stability CoverField Quadratic Real Finset
open scoped Classical
noncomputable section

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] {n : ℕ} {r : 𝓞 F}

lemma delta_weight (v : FinPlace E) (x y : E) :
    v.place.weight * -log (max (v.abv x) (v.abv y)) = delta v.mathlib x y / degree E := by
  have he : max (v.mathlib x) (v.mathlib y) = (max (v.abv x) (v.abv y))^v.deg := by
    rw [← v.abv_pow_deg,← v.abv_pow_deg]
    rcases le_total (v.abv x) (v.abv y) with h|h
    · rw [max_eq_right h,max_eq_right (pow_le_pow_left₀ (v.abv.nonneg _) h _)]
    · rw [max_eq_left h,max_eq_left (pow_le_pow_left₀ (v.abv.nonneg _) h _)]
  rw [delta,he,log_pow]
  change ((v.deg:ℝ)/degree E)*_ = _
  ring

lemma active_relevant (h : Triple n) : active E n h.big ⊆ relevant E n := by
  intro v hv
  obtain ⟨p,hp,hvp⟩ := active_above h hv
  exact mem_biUnion.mpr ⟨p,mem_insert_of_mem hp,hvp⟩

theorem transfer (h : Triple n) (hr : r^2=3) (q : E) (i : FinitePlace E → Fin 12)
    (A : Input F E) (hflag : A.flag = localFlag h r hr q i)
    (x : E) (hx : (A.x 0:E) = x) (hy : (A.x 1:E) = x*q)
    (j : ℝ) (S : FinitePlace E → ℝ)
    (hj : A.j = j) (hf : ∀ v, v.mathlib ∈ active E n h.big → A.S v = S v.mathlib)
    (s : Finset (FinitePlace E)) (hs : ∀ v, delta v x (x*q) ≠ 0 → v ∈ s)
    (hB : A.Bound) :
    earnings E n + 2*(7/√3)*(∑ v ∈ s, delta v x (x*q)/degree E) - charge n h.big S ≤
      (7/√3)*(j + log 8 + 4*log 8/degree E + log 12 + 4*Score.theta) := by
  let t := s ∪ relevant E n
  let e : FinitePlace E ≃ FinPlace E := FinitePlace.equivHeightOneSpectrum
  let f := localFlag h r hr q i
  let g (v : FinPlace E) := v.place.weight *
    ((f v).psi + 2*band.width*A.δ v - 2*(f v).w*A.S v)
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
  rw [Input.Bound,hflag] at hB
  rw [hh,hj,Input.D,width,length] at hB
  exact hB

end
end Erdos364.Relative
