import CoverFlags

namespace Erdos364.CoverField
open NumberField OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open Stability Real
open scoped Matrix
noncomputable section

variable {F E K : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Field K] [NumberField K] [Algebra F E] [Algebra E K] {n : ℕ} {r : 𝓞 F}
  {ζ z I : K} {q : E} {x : Fin 2 → E}
  (h : Triple n) (hr : r^2 = 3) (i : FinitePlace E → Fin 12)
  (v : FinPlace E)

lemma active_slope (hv : v.mathlib ∈ active E n h.big)
    (hx : x 0 ≠ 0) (hxq : x 1 = x 0*q)
    (hu : (algebraMap F E (r:F))^2 = 3)
    (hf : projected hu q n v.mathlib (i v.mathlib)) :
    (localFlag h r hr q i v).pivot x ≠ 0 ∧
    (localFlag h r hr q i v).slope x = flagRatio hu q (i v.mathlib) := by
  obtain ⟨ha,hb⟩ := localFlag_alpha h hr q i v hv hu
  obtain ⟨hc,hd⟩ := localFlag_beta h hr q i v hv hu
  have hp : (localFlag h r hr q i v).pivot x = x 0 * flagHot hu q (i v.mathlib) := by
    rw [Relative.Flag.pivot,hc,hd,hxq,flagHot]
    ring
  have he : (localFlag h r hr q i v).cross x = x 0 * flagError hu q (i v.mathlib) := by
    rw [Relative.Flag.cross,ha,hb,hxq,flagError]
    ring
  rw [Relative.Flag.slope,hp,he,mul_div_mul_left _ _ hx]
  exact ⟨mul_ne_zero hx (projected_norm h hu hv hf).2.1,rfl⟩

lemma inactive_slope (hv : v.mathlib ∉ active E n h.big)
    (hx : x 0 ≠ 0) (hxq : x 1 = x 0*q) :
    (localFlag h r hr q i v).pivot x ≠ 0 ∧
    (localFlag h r hr q i v).slope x = if v.mathlib q ≤ 1 then q else -q⁻¹ := by
  have hd := mt (active_iff_dvd h v).mpr hv
  by_cases hq : v.mathlib q ≤ 1
  · simp [Relative.Flag.slope,Relative.Flag.cross,Relative.Flag.pivot,Relative.Flag.α,
      Relative.Flag.β,localFlag,hd,hq,hxq,hx]
  · have hq0 : q ≠ 0 := by intro h; rw [h,map_zero] at hq; exact hq zero_le_one
    have hp : (localFlag h r hr q i v).pivot x = x 0*q := by
      simp [Relative.Flag.pivot,Relative.Flag.β,localFlag,hd,hq,hxq]
    have he : (localFlag h r hr q i v).cross x = -x 0 := by
      simp [Relative.Flag.cross,Relative.Flag.α,localFlag,hd,hq]
    rw [Relative.Flag.slope,hp,he,ite_eq_right hq]
    refine ⟨mul_ne_zero hx hq0,?_⟩
    rw [neg_div,← one_div,← mul_div_mul_left 1 q hx,mul_one]

lemma localFlag_at_aux (hz : ζ^2-algebraMap E K (algebraMap F E (r:F))*ζ+1 = 0)
    (hi : I^2 = -1) (he : z^12-1=2*I*n*z^6)
    (hq : algebraMap E K q = Orbit.coord (algebraMap E K (algebraMap F E (r:F))) ζ z)
    (hf : projected (order_sq (E:=E) hr) q n v.mathlib (i v.mathlib))
    (hx : x 0 ≠ 0) (hxq : x 1 = x 0*q)
    {p : Nat.Primes} (σ : E →+* ℂ_[p]) (hp : v.resPrime = p) (hm : atPlace σ = v.mathlib) :
    let f := localFlag h r hr q i v
    f.pivot x ≠ 0 ∧ ‖σ (f.slope x)‖ ≤ exp (-localC n p) ∧
      ∀ J : Jet ℂ_[p] ℂ_[p], J.Good (σ (algebraMap F E (r:F))) →
        ‖J.D (σ (f.slope x))‖ ≤ exp (-localD n p) := by
  dsimp only
  by_cases hv : v.mathlib ∈ active E n h.big
  · obtain ⟨hne,hsl⟩ := active_slope h hr i v hv hx hxq _ hf
    have hh := (active_iff_dvd h v).mp hv
    rw [hp] at hh
    rw [hsl]
    exact ⟨hne,padic_active σ h hh _ hz hi he rfl hq (by rw [hm]; exact hf)⟩
  · obtain ⟨hne,hsl⟩ := inactive_slope h hr i v hv hx hxq
    have hh := mt (active_iff_dvd h v).mpr hv
    rw [hp] at hh
    rw [hsl]
    have hh' := padic_inactive_signed σ h hh (order_sq (E:=E) hr) hz hi he rfl hq
    rw [hm] at hh'
    exact ⟨hne,hh'⟩

private lemma residue_eq {p : Nat.Primes} (w : PPlace E p.val) (hv : w.val = v) :
    v.resPrime = p := by
  subst v
  exact Subtype.ext w.property

private lemma atPlace_abv {p : Nat.Primes} (σ : E →+* ℂ_[p])
    (hσ : (PPlace.ofHom p σ).val = v) (y : E) : v.abv y = ‖σ y‖ := by
  subst v
  exact PPlace.abv_ofHom _ _ _

private lemma atPlace_mathlib {p : Nat.Primes} (σ : E →+* ℂ_[p])
    (hσ : (PPlace.ofHom p σ).val = v) : atPlace σ = v.mathlib := by
  apply (FinitePlace.maximalIdeal_inj _ _).mp
  have hm : v.mathlib.maximalIdeal = v := FinitePlace.maximalIdeal_mk v
  rw [hm]
  apply IsDedekindDomain.HeightOneSpectrum.ext
  apply Ideal.ext
  intro x
  have ht := FinitePlace.norm_lt_one_iff_mem E (atPlace σ).maximalIdeal x
  rw [FinitePlace.norm_embedding_eq,atPlace_eq,
    pow_lt_one_iff_of_nonneg (norm_nonneg _) (atDegree_pos σ).ne'] at ht
  rw [← FinPlace.abv_lt_one_iff v x,atPlace_abv v σ hσ]
  exact ht.symm

private lemma some_embedding :
    ∃ p : Nat.Primes, ∃ σ : E →+* ℂ_[p], (PPlace.ofHom p σ).val = v :=
  ⟨v.resPrime,realization v⟩

private lemma price_change {p q : Nat.Primes} (e : q = p) (g : Nat.Primes → ℝ)
    {x : ℝ} (hx : x ≤ exp (-g p)) : x ≤ exp (-g q) := e.symm ▸ hx

theorem localFlag_fits (hz : ζ^2-algebraMap E K (algebraMap F E (r:F))*ζ+1 = 0)
    (hi : I^2 = -1) (he : z^12-1=2*I*n*z^6)
    (hq : algebraMap E K q = Orbit.coord (algebraMap E K (algebraMap F E (r:F))) ζ z)
    (hf : projected (order_sq (E:=E) hr) q n v.mathlib (i v.mathlib))
    (hx : x 0 ≠ 0) (hxq : x 1 = x 0*q) :
    (localFlag h r hr q i v).Fits r v x := by
  obtain ⟨p,σ,hσ⟩ := some_embedding v
  have hp : v.resPrime = p := residue_eq v (PPlace.ofHom p σ) hσ
  obtain ⟨hne,hc,_⟩ := localFlag_at_aux h hr i v hz hi he hq hf hx hxq σ hp
    (atPlace_mathlib v σ hσ)
  refine ⟨hne,?_,?_⟩
  · rw [atPlace_abv v σ hσ]
    exact price_change hp (localC n) hc
  intro ℓ τ hτ J hg
  have hℓ : v.resPrime = ℓ := residue_eq v (PPlace.ofHom ℓ τ) hτ
  apply price_change hℓ (localD n)
  exact (localFlag_at_aux h hr i v hz hi he hq hf hx hxq τ hℓ (atPlace_mathlib v τ hτ)).2.2 J hg

end
end Erdos364.CoverField
