import CoverFits
import QuadraticMetric
import QuadraticTransfer
import JSP300.PointBound

namespace Erdos364.Relative
open NumberField OAI.NumberTheory.Transcendence.Arith ArchRoot CoverField Matrix
open Stability Quadratic
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [NumberField K] {r : K}

def rad (r : K) : base r := ⟨r,IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩

theorem rad_sq (hr : r^2=3) : (rad r)^2=3 := by
  apply (algebraMap (base r) K).injective
  rw [map_pow,map_ofNat]
  exact hr

def integralRad (hr : r^2=3) : 𝓞 (base r) :=
  ⟨rad r,IsIntegral.of_pow (n:=2) (by decide) (by
    rw [rad_sq hr]
    simpa using (isIntegral_natCast (B:=base r) (R:=ℤ) 3))⟩

theorem integralRad_sq (hr : r^2=3) : (integralRad hr)^2=3 := by
  apply Subtype.ext
  change algebraMap (𝓞 (base r)) (base r) ((integralRad hr)^2) =
    algebraMap (𝓞 (base r)) (base r) 3
  rw [map_pow,map_ofNat]
  exact rad_sq hr

theorem bridge (spec : SpectralInequality) : RelativeBound := by
  intro K _ _ _ _ n h hl r ζ I z hr hζ hi he hI q E hg hc hF hk i hp hs a ha ha' hb s hsup
  letI : IsGalois ℚ E := hg
  letI : IsTotallyComplex E := hc
  letI : IsGalois (base r) E := IsGalois.tower_top_of_isGalois ℚ (base r) E
  have h3 := integralRad_sq hr
  obtain ⟨A,hf,hx,hy,hM⟩ := make_input (F:=base r) (E:=E) (K:=K)
    (q:=generator r q) h h3 hF hk hζ i
      (fun v => localFlag_fits (q:=generator r q) h h3 i v hζ hi he rfl (hp _)
        (x:=![a,a*generator r q]) ha rfl) hs ha ha' hb (rank_row hk ha)
  have hα (v : FinPlace E) (hv : v.mathlib ∈ active E n h.big) :
      (A.flag v).α E 0 = embed (rootAt_sq q hr) (basis (i v.mathlib)).x ∧
      (A.flag v).α E 1 = embed (rootAt_sq q hr) (basis (i v.mathlib)).y := by
    rw [hf]
    exact localFlag_alpha h h3 (generator r q) i v hv (rootAt_sq q hr)
  obtain ⟨hj,hS⟩ := point_cost h hr hi he hI a ha i A hM hα
  exact transfer h h3 (generator r q) i A hf a hx hy _ _ hj hS s hsup (spec A)

theorem conditional (spec : SpectralInequality) (hc : Sieve.FineCensus 32736) :
    ¬ ∃ n : ℕ, Nat.Powerful n ∧ Nat.Powerful (n+1) ∧ Nat.Powerful (n+2) :=
  CoverField.conditional (bridge spec) hc

end
end Erdos364.Relative
