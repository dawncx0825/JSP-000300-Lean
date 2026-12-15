import QuadraticInput
import JSP300.PointRank
import JSP300.GraphInvariant

namespace Erdos364.Relative
open Finset NumberField OAI.NumberTheory.Transcendence.Arith ArchRoot CoverField Matrix
open scoped ComplexConjugate Classical
noncomputable section

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

def allRows (F : Type) [Field F] [NumberField F] [Algebra F E] (x : Fin 2 → 𝓞 E) :
    Matrix (Fin (Fintype.card Gal(E/F)) ⊕ Fin 2) (Fin 2) (𝓞 E) :=
  fun j => Sum.elim (fun i l =>
    RingOfIntegers.mapRingHom (((Fintype.equivFin Gal(E/F)).symm i).toRingEquiv.toRingHom)
      (x l)) (fun _ _ => 0) j

theorem slot_formula (x : Fin 2 → 𝓞 E) (τ : Gal(E/F)) (j : Fin 2) :
    (allRows F x (.inl (Fintype.equivFin _ τ)) j : E) = τ (x j : E) := by
  simp only [allRows,Sum.elim_inl,Equiv.symm_apply_apply,RingOfIntegers.mapRingHom_apply]
  rfl

theorem rows_product (x : Fin 2 → 𝓞 E) (σ : E →+* ℂ) :
    let T := (allRows F x).map fun a => σ a
    Tᴴ * T = ∑ τ : Gal(E/F), outer (σ (τ (x 0))) (σ (τ (x 1))) := by
  intro T
  have h (τ : Gal(E/F)) (j : Fin 2) :
      T (.inl (Fintype.equivFin _ τ)) j = σ (τ (x j)) := by
    change σ (allRows F x (.inl _) j) = _
    rw [slot_formula]
  have hz (i j : Fin 2) : T (.inr i) j = 0 := by
    change σ (0:E) = _
    rw [map_zero]
  ext i j : 1
  rw [Matrix.mul_apply,Fintype.sum_sum_type,Matrix.sum_apply]
  simp only [Matrix.conjTranspose_apply,hz,star_zero,zero_mul,sum_const_zero,add_zero]
  rw [← Equiv.sum_comp (Fintype.equivFin Gal(E/F))]
  apply Finset.sum_congr rfl
  intro τ _
  rw [h,h]
  fin_cases i <;> fin_cases j <;> rfl

def pack (r : 𝓞 F) (hr : r^2=3) (hF : Module.finrank ℚ F=2) (hk : 2 ≤ Module.finrank F E)
    (x : Fin 2 → 𝓞 E) (hx : x ≠ 0)
    (rank : ∃ τ : Gal(E/F), (x 0 : E)*τ (x 1) ≠ (x 1 : E)*τ (x 0))
    (f : FinPlace E → Flag F)
    (fits : ∀ v, (f v).Fits r v (fun j => x j)) (stable : Stable f)
    (finite : {v | ¬ (f v).Null}.Finite) : Input F E where
  r := r
  hr := hr
  hF := hF
  hk := hk
  x := x
  x_ne_zero := hx
  rank := rank
  flag := f
  fits := fits
  stable := stable
  finite := finite
  m := Fintype.card Gal(E/F)
  L := allRows F x
  slot τ := Sum.inl (Fintype.equivFin _ τ)
  slot_eq := slot_formula x
  Ldummy _ _ := rfl

theorem arch_product [IsGalois F E] [Algebra F ℂ] (x : Fin 2 → 𝓞 E) (σ : E →ₐ[F] ℂ) :
    let T := (allRows F x).map fun a => σ a
    Tᴴ * T = ∑ τ : E →ₐ[F] ℂ, outer (τ (x 0)) (τ (x 1)) := by
  exact (rows_product (F:=F) x σ.toRingHom).trans
    (Equiv.sum_comp (complexSlots σ) (fun τ => outer (τ (x 0)) (τ (x 1))))

end
end Erdos364.Relative
