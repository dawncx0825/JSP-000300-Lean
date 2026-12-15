import QuadraticInput

namespace Erdos364.Relative
open NumberField Matrix OAI.NumberTheory.Transcendence.Arith
open scoped ComplexConjugate
noncomputable section

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

lemma xi_conjugate (A : Input F E) (σ : E →+* ℂ) :
    A.Xi (ComplexEmbedding.conjugate σ) = (A.Xi σ)ᵀ := by
  let T := A.L.map fun x => σ x
  have he (x : E) : ComplexEmbedding.conjugate σ x = star (σ x) := rfl
  have ht : (A.L.map fun x => ComplexEmbedding.conjugate σ (x:E)) = Tᴴᵀ := by
    ext i j : 1
    exact he _
  rw [Input.Xi,Input.Xi,ht,transpose_add,transpose_one,transpose_smul,transpose_mul]
  change _ + _ • ((Tᴴᵀ)ᴴ * Tᴴᵀ) = _ + _ • (Tᵀ * Tᴴᵀ)
  congr 3
  ext i j : 1
  simp

lemma cost_conjugate (A : Input F E) (σ : E →+* ℂ) :
    ‖(A.Xi (ComplexEmbedding.conjugate σ)).det‖ = ‖(A.Xi σ).det‖ := by
  rw [xi_conjugate,det_transpose]

lemma fee_conjugate (A : Input F E) (v : FinPlace E) (σ : E →+* ℂ) :
    (A.flag v).fee (ComplexEmbedding.conjugate σ) (A.Xi (ComplexEmbedding.conjugate σ)) =
    (A.flag v).fee σ (A.Xi σ) := by
  let a := fun i => σ ((A.flag v).α E i)
  have he : (fun i => ComplexEmbedding.conjugate σ ((A.flag v).α E i)) = star a := rfl
  unfold Flag.fee
  rw [xi_conjugate,det_transpose,he]
  dsimp only
  rw [star_star,← transpose_nonsing_inv,vecMul_transpose,dotProduct_comm,
    dotProduct_mulVec]

end
end Erdos364.Relative
