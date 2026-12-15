import JSP300.Pair

namespace Erdos364.Lattice
open Zsqrtd
variable {D a : ℤ} {e : ℕ} {g t s : Zsqrtd D}

theorem conj_mem (ht : t ∈ (J a g)^e) : star t ∈ (J a (star g))^e := by
  have h := Ideal.mem_map_of_mem (starRingEnd (Zsqrtd D)) ht
  rw [Ideal.map_pow] at h
  simpa [J, Ideal.map_span, Set.image_insert_eq, starRingEnd_apply] using h

theorem conj_primitive (ht : PrimitiveVector ((J a g)^e) t) :
    PrimitiveVector ((J a (star g))^e) (star t) := by
  refine ⟨conj_mem ht.1,?_⟩
  intro k y hy he
  have hh := conj_mem hy
  rw [star_star] at hh
  apply ht.2 k _ hh
  have h := congrArg star he
  rwa [star_star,star_mul,star_intCast,mul_comm] at h

theorem J_neg (a : ℤ) (g : Zsqrtd D) : J a (-g) = J a g := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro x hx
    rcases (show x = (a:Zsqrtd D) ∨ x = -g by simpa using hx) with rfl | rfl
    · exact Ideal.subset_span (by simp)
    · exact neg_mem (Ideal.subset_span (by simp))
  · apply Ideal.span_le.mpr
    intro x hx
    rcases (show x = (a:Zsqrtd D) ∨ x = g by simpa using hx) with rfl | rfl
    · exact Ideal.subset_span (by simp)
    · exact neg_mem_iff.mp (Ideal.subset_span (by simp))

def HasPair (a : ℤ) (g : Zsqrtd D) (c d : ℕ) : Prop :=
  ∃ t s : Zsqrtd D, PrimitiveVector ((J a g)^3) t ∧
    PrimitiveVector ((J a (star g))^2) s ∧ t.norm = a^3*c ∧ s.norm = a^2*d ∧
    (t^2*s^3).re = a^6

variable {c d : ℕ}

theorem HasPair.conj (h : HasPair a g c d) : HasPair a (star g) c d := by
  obtain ⟨t,s,ht,hs,htn,hsn,hr⟩ := h
  refine ⟨star t,star s,conj_primitive ht,conj_primitive hs,
    by rw [norm_conj,htn],by rw [norm_conj,hsn],?_⟩
  rw [← star_pow,← star_pow,mul_comm,← star_mul]
  exact hr

theorem HasPair.neg (h : HasPair a g c d) : HasPair a (-g) c d := by
  unfold HasPair at *
  rwa [J_neg,star_neg,J_neg]

theorem normalize {x ε : ℤ} (he : ε^2 = 1)
    (h : HasPair a (⟨x,ε⟩ : Zsqrtd D) c d) :
    HasPair a (⟨|x|,1⟩ : Zsqrtd D) c d := by
  have hε : ε = 1 ∨ ε = -1 := by
    have hh : (ε-1)*(ε+1) = 0 := by linear_combination he
    rcases mul_eq_zero.mp hh with h | h <;> omega
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx]
    rcases hε with rfl|rfl
    · exact h
    · simpa using h.conj
  · rw [abs_of_nonpos hx]
    rcases hε with rfl|rfl
    · rw [show (⟨-x,1⟩:Zsqrtd D) = star (-(⟨x,1⟩:Zsqrtd D)) by ext <;> simp]
      exact h.neg.conj
    · rw [show (⟨-x,1⟩:Zsqrtd D) = -(⟨x,-1⟩:Zsqrtd D) by ext <;> simp]
      exact h.neg

end Erdos364.Lattice
