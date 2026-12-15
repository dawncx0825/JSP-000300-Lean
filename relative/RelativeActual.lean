import RelativeClear
import JSP300.CoverFieldPointGalois
import JSP300.CoverFieldPointLower
import JSP300.CoverFieldPointDegree

noncomputable section
set_option autoImplicit false
namespace Erdos364.Relative
open NumberField Module Erdos364.CoverField OAI.NumberTheory.Beal.Jets

variable {K : Type} [Field K] [NumberField K] {r ζ I z : K} {n : ℕ}

theorem base_root (hr : r^2 = 3) :
    ∃ a : 𝓞 (base r), a^2 = 3 ∧ algebraMap (base r) K a = r := by
  let u : base r := ⟨r,IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
  have hu : u^2 = 3 := by
    apply (algebraMap (base r) K).injective
    rw [map_pow,map_ofNat]
    exact hr
  have hI : IsIntegral ℤ u := by
    apply IsIntegral.of_pow (by decide : 0 < 2)
    rw [hu]
    simpa using (isIntegral_natCast (R:=ℤ) (B:=base r) 3)
  let a : 𝓞 (base r) := ⟨u,hI⟩
  refine ⟨a,?_,rfl⟩
  apply (IsFractionRing.injective (𝓞 (base r)) (base r))
  rw [map_pow,map_ofNat]
  exact hu

theorem base_discr (hr : r^2 = 3) : discr (base r) = 12 := by
  obtain ⟨_,ha,_⟩ := base_root hr
  exact quadratic_discr ha (base_degree hr)

structure Tower (p : Nat.Primes) (F E : Type) [Field F] [Field E] [NumberField F]
    [NumberField E] [Algebra F E] where
  P : Prism p F
  Q : Prism p E
  base_lifts : P.Lifts
  lifts : Q.Lifts
  along : Along (algebraMap F E) P Q
  change : ∀ t : E →+* E, Nonempty (Along t Q Q)

theorem point_prisms [IsGalois ℚ K] (hn : 1 < n) (hr : r^2 = 3)
    (hζ : ζ^2-r*ζ+1 = 0) (hi : I^2 = -1) (he : z^12-1 = 2*I*n*z^6)
    (hI : I = 2*ζ-r) (p : Nat.Primes) :
    Nonempty (Tower p (base r) (point r (Orbit.coord r ζ z))) := by
  let : Algebra.IsQuadraticExtension ℚ (base r) :=
    { toFree := inferInstance, finrank_eq_two' := base_degree hr }
  let : IsGalois ℚ (point r (Orbit.coord r ζ z)) :=
    point_galois (by omega : 0 < n) hr hζ hi he hI
  obtain ⟨P,Q,hP,hQ,A,B⟩ := joint_prisms p (base r) (point r (Orbit.coord r ζ z))
  exact ⟨⟨P,Q,hP,hQ,(A _).some,B⟩⟩

theorem exists_point_prisms (n : ℕ) (hn : 1 < n) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (r ζ I z : K),
      r^2 = 3 ∧ ζ^2-r*ζ+1 = 0 ∧ I^2 = -1 ∧ z^12-1 = 2*I*n*z^6 ∧ I = 2*ζ-r ∧
      discr (base r) = 12 ∧
      2 ≤ finrank (base r) (point r (Orbit.coord r ζ z)) ∧
      finrank (base r) (point r (Orbit.coord r ζ z)) ≤ 12 ∧
      IsGalois ℚ (point r (Orbit.coord r ζ z)) ∧
      IsTotallyComplex (point r (Orbit.coord r ζ z)) ∧
      ∀ p : Nat.Primes, Nonempty (Tower p (base r) (point r (Orbit.coord r ζ z))) := by
  obtain ⟨K,hK,hN,hG,_,r,ζ,I,z,hr,hζ,hi,he,hI⟩ := exists_complex n
  exact ⟨K,hK,hN,r,ζ,I,z,hr,hζ,hi,he,hI,base_discr hr,
    point_lower hn hr hζ hi he,point_degree hn hζ hi he hI,
    point_galois (by omega : 0 < n) hr hζ hi he hI,point_complex hn hr hζ hi he,
    point_prisms hn hr hζ hi he hI⟩

end Erdos364.Relative
