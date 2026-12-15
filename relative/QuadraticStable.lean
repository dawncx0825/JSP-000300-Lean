import QuadraticInput
import JSP300.CoverFieldLocal
import JSP300.StabilityLines

namespace Erdos364.Relative
open NumberField OAI.NumberTheory.Transcendence.Arith
open Stability CoverField Quadratic Real Finset
open scoped Classical
noncomputable section

variable {F E K : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [Field K] [NumberField K] [Algebra E K]
    {r ζ : K} {u : E} {n : ℕ}

theorem line_bound {s : Finset (FinitePlace E)} {w : FinitePlace E → ℝ}
    (hw : ∀ v ∈ s, 0 ≤ w v) (i : FinitePlace E → Fin 12) (P : FinitePlace E → Prop)
    (hP : ∀ a ∈ s, ∀ b ∈ s, P a → P b → i a = i b) :
    rho s w i ≤ ∑ v ∈ s, if P v then -w v/2 else w v/2 := by
  have h : rho s w i ≤ (∑ v ∈ s, w v)/2 - ∑ v ∈ s.filter P, w v := by
    apply sub_le_sub_left
    by_cases hex : ∃ v ∈ s, P v
    · obtain ⟨v,hv,hp⟩ := hex
      apply le_trans _ (le_sup' (fun j => ∑ a ∈ s.filter (fun a => i a = j), w a)
        (mem_univ (i v)))
      apply sum_le_sum_of_subset_of_nonneg
      · intro a ha
        obtain ⟨h1,h2⟩ := mem_filter.mp ha
        exact mem_filter.mpr ⟨h1,hP a h1 v hv h2 hp⟩
      · exact fun a ha _ => hw a (mem_filter.mp ha).1
    · have he : s.filter P = ∅ := by
        ext v
        simp only [mem_filter,notMem_empty,iff_false]
        exact fun hv => hex ⟨v,hv⟩
      rw [he,sum_empty]
      apply le_trans _ (le_sup' (fun j => ∑ a ∈ s.filter (fun a => i a = j), w a)
        (mem_univ (0:Fin 12)))
      exact sum_nonneg (fun v hv => hw v (mem_filter.mp hv).1)
  rw [sum_filter,sum_div,← sum_sub_distrib] at h
  refine h.trans_eq (sum_congr rfl fun v _ => ?_)
  split <;> ring

lemma finsum_places (f : FinPlace E → ℝ) {s : Finset (FinitePlace E)}
    (h : ∀ v, v.mathlib ∉ s → f v = 0) :
    ∑ᶠ v, f v = ∑ v ∈ s, f (FinitePlace.equivHeightOneSpectrum v) := by
  let e : FinitePlace E ≃ FinPlace E := FinitePlace.equivHeightOneSpectrum
  rw [finsum_eq_finsetSum_of_support_subset (s:=s.map e.toEmbedding),sum_map]
  · rfl
  intro v hv
  refine mem_map.mpr ⟨v.mathlib,?_,e.apply_symm_apply _⟩
  by_contra hh
  exact hv (h v hh)

theorem stable_of_weight (h : Triple n) (hu : u^2=3) (hr : r^2=3)
    (hur : algebraMap E K u = r) (hζ : ζ^2-r*ζ+1=0)
    (i : FinitePlace E → Fin 12) (hs : 9.69 < rho (active E n h.big) (weight n) i)
    (f : FinPlace E → Flag F)
    (h0 : ∀ v, v.mathlib ∉ active E n h.big → (f v).w = 0)
    (hw : ∀ v, v.mathlib ∈ active E n h.big → v.place.weight*(f v).w = weight n v.mathlib)
    (hx : ∀ v, v.mathlib ∈ active E n h.big →
      (f v).α E 0 = embed hu (basis (i v.mathlib)).x ∧
      (f v).α E 1 = embed hu (basis (i v.mathlib)).y) : Stable f := by
  have hR : band.width < 9.69 := by
    rw [width,div_lt_iff₀ (by positivity)]
    linarith [Score.root_bounds.1]
  refine ⟨_,hR.trans hs,?_⟩
  intro z hz
  let s := active E n h.big
  let e : FinitePlace E ≃ FinPlace E := FinitePlace.equivHeightOneSpectrum
  have hm (v : FinitePlace E) : (e v).mathlib = v := e.symm_apply_apply _
  let P := fun v => (f (e v)).cross z = 0
  have hn : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
    by_contra! hh
    exact hz (funext fun j => by fin_cases j <;> simp [hh])
  let g := algebraMap E K
  have hi (v : FinitePlace E) (hv : v ∈ s) (hp : P v) :
      incident (g.comp (embed hu)) sq_root (g (z 0)) (g (z 1)) (i v) := by
    have H := hx (e v) (by rw [hm]; exact hv)
    rw [hm] at H
    unfold P Flag.cross at hp
    rw [H.1,H.2] at hp
    unfold incident
    rw [RingHom.comp_apply,RingHom.comp_apply,← map_mul,← map_mul,← map_sub]
    rw [show z 0 * embed hu (Directions.flag sq_root (i v).val).y -
        z 1 * embed hu (Directions.flag sq_root (i v).val).x = 0 by
          unfold basis at hp; linear_combination -hp,map_zero]
  have hi' (a : FinitePlace E) (ha : a ∈ s) (b : FinitePlace E) (hb : b ∈ s)
      (pa : P a) (pb : P b) : i a = i b :=
    unique_direction (g.comp (embed hu)) sq_root
      (Directions.primitive (by norm_num) (by norm_num) hr hζ)
      (by rw [RingHom.comp_apply,embed_root]; exact hur.symm ▸ hζ)
      (hn.imp (map_ne_zero g).mpr (map_ne_zero g).mpr) (hi a ha pa) (hi b hb pb)
  rw [finsum_places _ (s:=s) (fun v hv => by simp [h0 v hv])]
  refine (line_bound (w:=weight n)
    (fun v hv => (mass_pos h hv).le.trans (stable_weight h hv).1) i P hi').trans_eq ?_
  apply sum_congr rfl
  intro v hv
  have h' := hw (e v) (by rw [hm]; exact hv)
  rw [hm] at h'
  change (if P v then _ else _) = (e v).place.weight *
    (if (f (e v)).cross z = 0 then _ else _)
  unfold P
  rw [← h']
  split <;> ring

end
end Erdos364.Relative
