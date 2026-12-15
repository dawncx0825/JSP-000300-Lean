import JSP300.GraphCost
import JSP300.PointRows

namespace Erdos364.ArchRoot
open Matrix Real Finset
open scoped ComplexConjugate
noncomputable section

def changeBasis (r ζ : ℂ) : Herm2 := !![ζ-r,ζ;1,-1]

lemma change_det {r ζ : ℂ} (hI : (2*ζ-r)^2 = -1) :
    ‖(changeBasis r ζ).det‖ = 1 := by
  have hh : (changeBasis r ζ).det = -(2*ζ-r) := by
    simp [changeBasis,det_fin_two]; ring
  rw [hh,norm_neg]
  exact Directions.unit_norm (n:=4) (by decide) (by rw [show 4=2*2 by rfl,pow_mul,hI]; norm_num)

lemma change_initial (r ζ : ℂ) :
    (changeBasis r ζ)ᴴ * changeBasis r ζ = initial r ζ := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [changeBasis,initial,outer,mul_apply,Fin.sum_univ_two]

lemma change_outer (r ζ x y : ℂ) :
    (changeBasis r ζ)ᴴ * outer x y * changeBasis r ζ =
      outer (y-(r-ζ)*x) (ζ*x-y) := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [changeBasis,outer,mul_apply,Fin.sum_univ_two] <;> ring

lemma change_row {r ζ t x : ℂ} (hI : (2*ζ-r)^2 = -1) (ht : t+1 ≠ 0) (hx : x ≠ 0)
    (D : ℝ) :
    (exp (-D):ℂ) • ((changeBasis r ζ)ᴴ * outer x (x*Orbit.coord r ζ t) * changeBasis r ζ) =
    (exp (2*CoverField.splitLog x t-D):ℂ) • projector t := by
  let a := x/(t+1)*(2*ζ-r)
  have ha : x*Orbit.coord r ζ t-(r-ζ)*x = a*t := by
    unfold Orbit.coord a
    field_simp; ring
  have hb : ζ*x-x*Orbit.coord r ζ t = a := by
    unfold Orbit.coord a
    field_simp; ring
  have h1 : ‖2*ζ-r‖ = 1 :=
    Directions.unit_norm (n:=4) (by decide) (by rw [show 4=2*2 by rfl,pow_mul,hI]; norm_num)
  have hp : 0 < ‖x/(t+1)‖ := norm_pos_iff.mpr (div_ne_zero hx ht)
  have he : exp (-D) * (‖a‖^2*(1+‖t‖^2)) = exp (2*CoverField.splitLog x t-D) := by
    unfold a CoverField.splitLog
    rw [norm_mul,h1,mul_one,show 2*(log ‖x/(t+1)‖+log (1+‖t‖^2)/2)-D =
      -D+(↑(2:ℕ)*log ‖x/(t+1)‖+log (1+‖t‖^2)) by push_cast; ring,
      exp_add (-D),exp_add,exp_nat_mul,exp_log hp,exp_log (by positivity)]
  rw [change_outer,ha,hb,scaled_outer,smul_smul,← Complex.ofReal_mul,he]

variable {ι : Type*} [Fintype ι]

def xi (x y : ι → ℂ) (D : ℝ) : Herm2 := 1 + (exp (-D):ℂ) • ∑ i, outer (x i) (y i)

theorem change_xi {r ζ : ℂ} {x t : ι → ℂ} (hI : (2*ζ-r)^2 = -1)
    (ht : ∀ i, t i+1 ≠ 0) (hx : ∀ i, x i ≠ 0) (D : ℝ) :
    let P := changeBasis r ζ
    Pᴴ * xi x (fun i => x i*Orbit.coord r ζ (t i)) D * P =
      graph r ζ t (multiplier D (fun i => CoverField.splitLog (x i) (t i))) := by
  intro P
  rw [xi,mul_add,mul_one,add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul,
    Finset.smul_sum,graph,show Pᴴ * P = initial r ζ from change_initial r ζ]
  congr 1
  apply sum_congr rfl
  intro i _
  exact change_row hI (ht i) (hx i) D

end
end Erdos364.ArchRoot
