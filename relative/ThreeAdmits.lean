import ThreeFits

/-! The relative comparison can raise d to zero at every place over 3
when 27 divides the product of the neighbours. The row, its stability,
and all of its Archimedean costs are unchanged. -/
namespace Erdos364.Relative.Three

open NumberField OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open Stability Real CoverField
open scoped Classical
set_option maxHeartbeats 65000
noncomputable section

variable {F E K : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Field K] [NumberField K] [Algebra F E] [Algebra E K] {n : ℕ}
  {p : Nat.Primes} {u q : E} {ζ z I r : K}

private lemma good_root {L : Type} [NormedField L] [IsUltrametricDist L]
    (σ : E →+* L) {b b' : 𝓞 F} (hb : b^2 = 3) (hb' : b'^2 = 3)
    (J : Jet L L) (hg : J.Good (σ (algebraMap F E (b':F)))) :
    J.Good (σ (algebraMap F E (b:F))) := by
  have ht : b^2 = b'^2 := hb.trans hb'.symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with hh|hh
  · rw [hh]; exact hg
  · rw [hh]; change J.Good (σ (algebraMap F E (-(b':F))))
    rw [map_neg,map_neg]; exact hg.neg

private lemma residue_eq (v : FinPlace E) {p : Nat.Primes} (w : PPlace E p.val) (hv : w.val = v) :
    v.resPrime = p := by
  subst v
  exact Subtype.ext w.property

private lemma atPlace_abv (v : FinPlace E) {p : Nat.Primes} (σ : E →+* ℂ_[p])
    (hσ : (PPlace.ofHom p σ).val = v) (y : E) : v.abv y = ‖σ y‖ := by
  subst v
  exact PPlace.abv_ofHom _ _ _

private lemma atPlace_mathlib (v : FinPlace E) {p : Nat.Primes} (σ : E →+* ℂ_[p])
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

private lemma dispatch (q : E) (x : FinPlace E → E)
    (hs : ∀ w : FinPlace E, w.resPrime.val = 3 →
      x w = if w.mathlib q ≤ 1 then q else -q⁻¹)
    (v : FinPlace E) (hv : v.resPrime.val = 3) (w : FinPlace E) (hw : w = v)
    (r : ℕ) (hr : w.resPrime.val = r)
    (m : FinitePlace E) (hm : m = w.mathlib)
    (D : E → Prop) (hd : r = 3 → D (if m q ≤ 1 then q else -q⁻¹)) :
    D (x v) := by
  subst v
  subst m
  rw [hs _ hv]
  exact hd (hr.symm.trans hv)

private def Valid (A : Input F E) (q : E) : Prop :=
  ∀ {p : Nat.Primes} (σ : E →+* ℂ_[p]), p.val = 3 →
    ∀ J : Jet ℂ_[p] ℂ_[p], J.Good (σ (algebraMap F E (A.r : F))) →
      ‖J.D (σ (if atPlace σ q ≤ 1 then q else -q⁻¹))‖ ≤ 1

private lemma admits_of_valid (A : Input F E) (hs : ∀ w : FinPlace E, w.resPrime.val = 3 →
    (A.flag w).slope (fun i => (A.x i:E)) = if w.mathlib q ≤ 1 then q else -q⁻¹)
    (hd : Valid A q) : Admits A := by
  intro v hv p σ hσ J hg
  exact dispatch q (fun w => (A.flag w).slope (fun i => (A.x i:E))) hs
    v hv v rfl p.val (congrArg Subtype.val (residue_eq v (PPlace.ofHom p σ) hσ))
    (atPlace σ) (atPlace_mathlib v σ hσ) (fun y => ‖J.D (σ y)‖ ≤ 1) (fun hp => hd σ hp J hg)

private lemma valid_three {b : 𝓞 F} (h : Triple n) (h27 : 27 ∣ (n-1)*(n+1))
    (hr : b^2 = 3) (hz : ζ^2-algebraMap E K (algebraMap F E (b:F))*ζ+1 = 0)
    (hi : I^2 = -1) (he : z^12-1=2*I*n*z^6)
    (hq : algebraMap E K q = Orbit.coord (algebraMap E K (algebraMap F E (b:F))) ζ z)
    (A : Input F E) : Valid A q := by
  intro p σ hp J hg
  exact padic σ h h27 hp (order_sq hr) hz hi he rfl hq J (good_root σ hr A.hr J hg)

theorem admits {b : 𝓞 F} (h : Triple n) (h27 : 27 ∣ (n-1)*(n+1))
    (hr : b^2 = 3) (i : FinitePlace E → Fin 12)
    (hz : ζ^2-algebraMap E K (algebraMap F E (b:F))*ζ+1 = 0)
    (hi : I^2 = -1) (he : z^12-1=2*I*n*z^6)
    (hq : algebraMap E K q = Orbit.coord (algebraMap E K (algebraMap F E (b:F))) ζ z)
    (A : Input F E) (hf : A.flag = localFlag h b hr q i)
    {a : E} (ha : a ≠ 0) (hx : (A.x 0:E) = a) (hy : (A.x 1:E) = a*q) :
    Admits A := by
  have hs (w : FinPlace E) (hw : w.resPrime.val = 3) :
      (A.flag w).slope (fun i => (A.x i:E)) =
        if w.mathlib q ≤ 1 then q else -q⁻¹ := by
    have hu : w.mathlib ∉ active E n h.big := by
      rw [active_iff_dvd h w,hw]; exact not_dvd h h27
    rw [hf]
    exact (inactive_slope h hr i w (q:=q) (x:=fun i => (A.x i:E)) hu
      (by simpa only [hx] using ha) (by rw [hx,hy])).2
  exact admits_of_valid A hs (valid_three h h27 hr hz hi he hq A)

end
end Erdos364.Relative.Three
