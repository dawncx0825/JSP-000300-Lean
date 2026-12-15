import JSP300.GraphChange

namespace Erdos364.ArchRoot
open Matrix
open scoped ComplexConjugate
noncomputable section
variable {P : Herm2}

lemma volume_change (hP : ‖P.det‖ = 1) (A : Herm2) :
    volumeCost (Pᴴ * A * P) = volumeCost A := by
  simp [volumeCost,Matrix.det_mul,Matrix.det_conjTranspose,hP]

lemma inverse_change (hP : ‖P.det‖ = 1) (A : Herm2) :
    P * ((Pᴴ * A * P)⁻¹ * Pᴴ) = A⁻¹ := by
  have h1 : IsUnit P.det := isUnit_iff_ne_zero.mpr
    (norm_ne_zero_iff.mp (hP ▸ (by norm_num : (1:ℝ) ≠ 0)))
  have h2 : IsUnit Pᴴ.det := by rw [Matrix.det_conjTranspose]; exact h1.star
  rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,mul_nonsing_inv _ h1,Matrix.one_mul,Matrix.mul_assoc,
    nonsing_inv_mul _ h2,Matrix.mul_one]

lemma fee_change (hP : ‖P.det‖ = 1) (A : Herm2) (u : Vec2) :
    flagCost (Pᴴ * A * P) (Pᴴ *ᵥ u) = flagCost A u := by
  rw [flagCost,flagCost,volume_change hP,star_mulVec,conjTranspose_conjTranspose,
    ← dotProduct_mulVec,mulVec_mulVec,mulVec_mulVec,Matrix.mul_assoc P _ Pᴴ,inverse_change hP]

lemma change_flag (r ζ x y : ℂ) :
    (changeBasis r ζ)ᴴ *ᵥ (star ![x,y]) =
      ![conj (y-(r-ζ)*x),conj (ζ*x-y)] := by
  ext i
  fin_cases i <;> simp [changeBasis,mulVec,dotProduct,Fin.sum_univ_two] <;> ring

end
end Erdos364.ArchRoot
