import CoverFits
import JSP300.ThreeSigned

/-! The relative comparison can raise d to zero at every place over 3
when 27 divides the product of the neighbours. The row, its stability,
and all of its Archimedean costs are unchanged. -/
namespace Erdos364.Relative.Three

open NumberField OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open Stability Real CoverField
open scoped Classical
set_option maxHeartbeats 120000
noncomputable section

variable {F E K : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Field K] [NumberField K] [Algebra F E] [Algebra E K] {n : ℕ}
  {p : Nat.Primes} {u q : E} {ζ z I r : K}

lemma not_dvd (h : Triple n) (h27 : 27 ∣ (n-1)*(n+1)) : ¬3 ∣ n := by
  have hd := dvd_trans (by decide : 3 ∣ 27) h27
  have := h.big
  intro hn
  rcases Nat.prime_three.dvd_mul.mp hd with hm|hm <;> omega

lemma padic (σ : E →+* ℂ_[p]) (h : Triple n) (h27 : 27 ∣ (n-1)*(n+1))
    (hp : p.val = 3) (hu : u^2 = 3) (hz : ζ^2-r*ζ+1 = 0)
    (hi : I^2 = -1) (he : z^12-1=2*I*n*z^6)
    (hur : algebraMap E K u = r) (hq : algebraMap E K q = Orbit.coord r ζ z)
    (J : Jet ℂ_[p] ℂ_[p]) (hg : J.Good (σ u)) :
    ‖J.D (σ (if atPlace σ q ≤ 1 then q else -q⁻¹))‖ ≤ 1 := by
  obtain ⟨τ,hτ⟩ := extend_padic (K:=K) σ
  have h3 : ‖(3:ℂ_[p])‖ < 1 := by
    rw [show (3:ℂ_[p]) = (p.val:ℂ_[p]) by exact_mod_cast hp.symm]
    exact norm_prime_lt p
  exact three_signed σ τ hτ h h27 h3 hu hz hi he hur hq J hg (atPlace_unit σ q)

end
end Erdos364.Relative.Three
