import JSP300.Symmetry

namespace Erdos364.Fraction
open Zsqrtd Erdos364.Lattice
variable {a x D : ℤ} {g : Zsqrtd D}

lemma same (h : x = 0 ∨ 2*x = a) :
    J a (star (⟨x,1⟩ : Zsqrtd D)) = J a (⟨x,1⟩ : Zsqrtd D) := by
  let z := (⟨x,1⟩ : Zsqrtd D)
  have hh : z + star z = 0 ∨ z + star z = (a:Zsqrtd D) := by
    rcases h with h|h
    · left; ext <;> simp [z,h]
    · right; ext <;> simp [z]; omega
  have aux {u v : Zsqrtd D} (he : u+v = 0 ∨ u+v = (a:Zsqrtd D)) :
      J a u ≤ J a v := by
    apply Ideal.span_le.mpr
    intro w hw
    rcases (show w = (a:Zsqrtd D) ∨ w = u by simpa using hw) with rfl|hw
    · exact Ideal.subset_span (by simp)
    rw [hw]
    have huv : u+v ∈ J a v := by
      rcases he with he|he
      · rw [he]; exact Ideal.zero_mem _
      · rw [he]; exact Ideal.subset_span (by simp)
    have hu := Ideal.sub_mem (J a v) huv (show v ∈ J a v from Ideal.subset_span (by simp))
    rwa [add_sub_cancel_right] at hu
  exact le_antisymm (aux (by rw [add_comm]; exact hh)) (aux hh)

theorem orient {c d : ℕ} {flip : Bool}
    (h : HasPair a g c d) (hs : flip = true → J a (star g) = J a g) :
    ∃ t s : Zsqrtd D, PrimitiveVector ((J a g)^3) t ∧
      PrimitiveVector ((J a (star g))^2) s ∧ t.norm = a^3*c ∧ s.norm = a^2*d ∧
      (t^2*s^3).re = a^6 ∧ (flip = true → 0 ≤ t.re*t.im) := by
  obtain ⟨t,s,ht,hu,hn,hm,hr⟩ := h
  by_cases ho : flip = true → 0 ≤ t.re*t.im
  · exact ⟨t,s,ht,hu,hn,hm,hr,ho⟩
  push Not at ho
  have he := hs ho.1
  have ht' := conj_primitive ht
  have hu' := conj_primitive hu
  rw [he] at ht'
  rw [star_star,← he] at hu'
  refine ⟨star t,star s,ht',hu',by rw [norm_conj,hn],by rw [norm_conj,hm],?_,?_⟩
  · rw [← star_pow,← star_pow,mul_comm,← star_mul]
    exact hr
  · intro _
    rw [re_star,im_star,mul_neg]
    exact neg_nonneg.mpr ho.2.le

end Erdos364.Fraction
#print axioms Erdos364.Fraction.orient
