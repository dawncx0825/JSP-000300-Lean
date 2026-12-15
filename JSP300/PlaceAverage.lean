import JSP300.PointIndex
import Mathlib.Algebra.BigOperators.Expect

namespace Erdos364.CoverField
open NumberField Stability Finset
open scoped BigOperators Classical

variable {E : Type*} [Field E] [NumberField E]

/-- Each infinite place occurs with its real or complex multiplicity. -/
theorem avg_eq_expect (f : InfinitePlace E → ℝ) :
    avg f = 𝔼 σ : E →+* ℂ, f (InfinitePlace.mk σ) := by
  rw [avg,degree,Fintype.expect_eq_sum_div_card,Embeddings.card]
  congr 1
  rw [← Finset.sum_fiberwise _ (fun σ : E →+* ℂ => InfinitePlace.mk σ)]
  apply sum_congr rfl
  intro v _
  rw [← InfinitePlace.card_filter_mk_eq,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun _ h => congrArg f (mem_filter.mp h).2.symm

theorem avg_eq_expect_of_conjugate (g : (E →+* ℂ) → ℝ)
    (hg : ∀ σ, g (ComplexEmbedding.conjugate σ) = g σ) :
    avg (fun v : InfinitePlace E => g v.embedding) = 𝔼 σ : E →+* ℂ, g σ := by
  rw [avg_eq_expect]
  apply Finset.expect_congr rfl
  intro σ _
  rcases InfinitePlace.embedding_mk_eq σ with h|h
  · rw [h]
  · rw [h,hg]

theorem avg_eq_expect_of_embedding (f : InfinitePlace E → ℝ) (g : (E →+* ℂ) → ℝ)
    (hf : ∀ v, f v = g v.embedding)
    (hg : ∀ σ, g (ComplexEmbedding.conjugate σ) = g σ) :
    avg f = 𝔼 σ : E →+* ℂ, g σ := by
  rw [funext hf]
  exact avg_eq_expect_of_conjugate g hg

end Erdos364.CoverField
