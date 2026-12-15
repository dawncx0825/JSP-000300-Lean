import JSP300.ThreeJet
import JSP300.CoverFieldLabels

namespace Erdos364.CoverField

variable {n : ℕ} {E K L : Type*} [Field E] [Field K] [NormedField L]
  [CharZero L] [IsUltrametricDist L] [Algebra E K] {u q : E} {r ζ I z : K}

lemma three_signed (σ : E →+* L) (τ : K →+* L)
    (hτ : ∀ x : E, τ (algebraMap E K x) = σ x)
    (h : Triple n) (h27 : 27 ∣ (n-1)*(n+1))
    (h3 : ‖(3:L)‖ < 1) (hu : u^2 = 3) (hz : ζ^2-r*ζ+1 = 0)
    (hi : I^2 = -1) (he : z^12-1=2*I*n*z^6)
    (hur : algebraMap E K u = r) (hq : algebraMap E K q = Orbit.coord r ζ z)
    (J : Jet L L) (hg : J.Good (σ u)) {P : Prop} [Decidable P]
    (hp : P ↔ ‖σ q‖ ≤ 1) :
    ‖J.D (σ (if P then q else -q⁻¹))‖ ≤ 1 := by
  have hu' : (σ u)^2 = 3 := by rw [← map_pow,hu,map_ofNat]
  have hn : 0 < n := by have := h.big; omega
  have hb : (τ ζ)^2-σ u*τ ζ+1 = 0 := by
    rw [← hτ u,hur]
    simpa only [map_pow,map_mul,map_sub,map_add,map_zero,map_one] using congrArg τ hz
  have hj : (τ I)^2 = -1 := by rw [← map_pow,hi,map_neg,map_one]
  have hw : (τ z)^12-1=2*τ I*n*(τ z)^6 := by
    simpa only [map_pow,map_mul,map_sub,map_one,map_ofNat,map_natCast] using congrArg τ he
  have hcoord : σ q = Orbit.coord (σ u) (τ ζ) (τ z) := by
    rw [← hτ u,← hτ q,hur,hq]
    simp only [Orbit.coord,map_div₀,map_mul,map_add,map_sub,map_one]
  have hw0 := Orbit.denom (Orbit.off_target hj hn hw)
  have hu0 := Directions.unit_norm (n:=4) (by decide) (t:=τ I)
    (by rw [show 4=2*2 by rfl,pow_mul,hj]; norm_num)
  have hw1 := Directions.cover_unit (Jet.mul_bound
    (Jet.mul_bound (by simpa using IsUltrametricDist.norm_natCast_le_one L 2) hu0.le)
    (IsUltrametricDist.norm_natCast_le_one L n)) hw
  have ht := Jet.inactive_three_deep h h27 h3 hu' hg hb hj hw
  rw [inactive_coord hu' hb hw1 hw0,← hcoord] at ht
  simp only [hp]
  split
  · rename_i hq'; rw [ite_eq_left hq'] at ht; exact ht.2
  · rename_i hq'; rw [ite_eq_right hq'] at ht; rw [map_neg,map_inv₀]
    have hi' : J.Good ((σ q)⁻¹) := ⟨ht.1,by simpa using ht.2⟩
    simpa using hi'.neg.2

end Erdos364.CoverField
