/-
Adapted from OpenAI math d8a83e95 NeutralSubstitution/Balance.lean,
Apache 2.0. The cooling bill uses the full set of auxiliary bands.
-/
import NeutralStar
import OAI.NumberTheory.Beal.NeutralSubstitution.Balance
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace Erdos364.Relative.Neutral
open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter OAI.NumberTheory.Beal
open Cone WindowPrice
open NeutralSubstitution (Signals denominators cooling_plan cooling)
open scoped Classical Topology

variable {R K : Type} [Field R] [NumberField R] [Field K] [NumberField K] [Algebra R K]

structure Plan (I : Band) (δ : ℝ) (G : FinPlace K → Prop)
    {m : ℕ} (D : Gal(K/ℚ) → Fin m → Band) (M : ℝ) where
  scale : FinPlace K → ℝ
  range (v) : scale v ∈ Set.Icc (0 : ℝ) 1
  hits (v σ i) : v.resPrime ∈ denominators I (D σ i) → G v ∧ scale v = cooling I δ v.resPrime
  cost (V : Finset (FinPlace K)) : ∑ v ∈ V, v.place.weight * scale v ≤ M

variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
  {J : Type} [Fintype J] (Y : Signals K A J)
  (s : Input R K) (S : Finset (FinPlace K))

lemma selection (hpnt : PrimeEstimate.Result) (hs : PrimeResult split12) (hi : PrimeResult inert12)
    (hS : ∀ v ∉ S, (s.flag v).w = 0)
    {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ)
    {G : FinPlace K → Prop} (hG : ∀ᶠ v in cofinite, G v) :
    ∀ᶠ d in 𝓝[<] (s.window.width/2),
      ∃ hd : 0 ≤ d, ∃ C > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ∀ R : ℝ,
        ∃ p : Nat.Primes, R ≤ log p.val ∧
          ∃ (m : ℕ) (a : Aux s S d p m),
            κ * (star Y a hd hκ).fee ≤ ε ∧
              Nonempty (Plan s.window δ G a.D (C * log p.val)) := by
  obtain ⟨c,hc,B,hB⟩ := cooling_plan hpnt s.window hδ hG
  filter_upwards [auxiliary s S hpnt hs hi hS,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (half_pos s.window.width_pos))] with d h hd'
  have hd := (show 0 < d from hd').le
  obtain ⟨z,C,hC,h⟩ := h
  have hk : 0 < Fintype.card Gal(K/ℚ) := Fintype.card_pos
  refine ⟨hd,Fintype.card Gal(K/ℚ)*c*C,by positivity,fun ε hε R => ?_⟩
  obtain ⟨p,hp,m,hm,ha⟩ := h R
  obtain ⟨B',hB'⟩ := star_fee Y s S p m hd hκ z hε
  obtain ⟨a,hlo,hz⟩ := ha (max B B')
  let f := Fintype.equivFin (Gal(K/ℚ) × Fin m)
  let D := fun i => a.D (f.symm i).1 (f.symm i).2
  obtain ⟨P⟩ := hB _ D (fun i => (le_max_left ..).trans (hlo _ _))
  refine ⟨p,hp,m,a,hB' a (fun σ i => (le_max_right ..).trans (hlo σ i)) hz,
    ⟨⟨P.scale,P.range,?_,?_⟩⟩⟩
  · intro v σ i hv
    exact P.hits v (f (σ,i)) (by simpa [D] using hv)
  · intro V
    apply (P.cost V).trans
    rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    calc
      _ = Fintype.card Gal(K/ℚ)*c*(m:ℝ) := by ring
      _ ≤ Fintype.card Gal(K/ℚ)*c*(C*log p.val) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
      _ = _ := by ring

end Erdos364.Relative.Neutral
