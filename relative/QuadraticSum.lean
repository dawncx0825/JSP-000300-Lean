import QuadraticStable
import CoverFlags

namespace Erdos364.Relative
open NumberField OAI.NumberTheory.Transcendence.Arith
open Stability CoverField Quadratic Real Finset Score
open scoped Classical
noncomputable section

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  {n : ℕ} {r : 𝓞 F}

def net (f : Flag F) := f.psi - f.w*log 2

theorem evaluate_net (h : Triple n) (hr : r^2=3) (q : E)
    (i : FinitePlace E → Fin 12) (v : FinPlace E) (hs : v.resPrime.val ∈ support n) :
    v.place.weight * net (localFlag h r hr q i v) =
      contribution n v.resPrime.val v.mathlib := by
  let p := v.resPrime
  have hp : p.val.Prime := p.prop
  have hp0 : 0 < log p.val := log_pos (by exact_mod_cast hp.one_lt)
  rw [contribution_eq h hs (mathlib_above v),ell_mathlib]
  have hc : net (localFlag h r hr q i v) =
      localGain p.val (n.factorization p.val)*log p.val := by
    rw [net,Flag.psi,psi]
    change Stability.psi (localC n p) (localD n p) (localW n p) - localW n p*log 2 = _
    obtain ⟨_,hm⟩ := support_cases h hs
    by_cases hd : p.val ∣ n
    · have hn : n ≠ 0 := by have := h.big; omega
      have h2 := (hp.pow_dvd_iff_le_factorization hn).mp (powerful_iff.mp h.mid _ hp hd)
      simp only [localC,localD,localW,ite_eq_left hd]
      exact Stability.local_score _ _ h2 _ hp0
    · have he := Nat.factorization_eq_zero_of_not_dvd hd
      have hp3 : p.val = 3 := (hm.resolve_left (by change 2 ≤ n.factorization p.val → False; omega)).1
      rw [localC,localD,localW,ite_eq_right hd,ite_eq_right hd,ite_eq_right hd,
        ite_eq_left hp3,zero_mul,sub_zero,he,hp3]
      exact inactive_three (log (↑(3:ℕ):ℝ)) (log_nonneg (by norm_num))
  rw [hc]
  unfold p
  ring

theorem net_zero (f : Flag F) (h : f.Null) : net f = 0 := by
  rw [net,Flag.psi,psi]
  change Stability.psi f.c f.d f.w - f.w*log 2 = 0
  rw [h.1,h.2.1,h.2.2,inactive_score]
  simp

def relevant (E : Type) [Field E] [NumberField E] (n : ℕ) :=
  (support n).biUnion (above E)

theorem net_support (h : Triple n) (hr : r^2=3) (q : E)
    (i : FinitePlace E → Fin 12) (v : FinPlace E) (hv : v.mathlib ∉ relevant E n) :
    net (localFlag h r hr q i v) = 0 := by
  have hs : v.resPrime.val ∉ support n :=
    fun hs => hv (mem_biUnion.mpr ⟨_,hs,mathlib_above v⟩)
  rw [support,mem_insert,not_or] at hs
  apply net_zero
  apply localFlag_null h hr q i v _ hs.1
  rw [active_iff_dvd h v]
  exact fun hd => hs.2 (Nat.mem_primeFactors.mpr
    ⟨v.resPrime.prop,hd,by have := h.big; omega⟩)

theorem net_sum (h : Triple n) (hr : r^2=3) (q : E) (i : FinitePlace E → Fin 12)
    (s : Finset (FinitePlace E)) (hs : relevant E n ⊆ s) :
    let e : FinitePlace E ≃ FinPlace E := FinitePlace.equivHeightOneSpectrum
    ∑ w ∈ s, (e w).place.weight * net (localFlag h r hr q i (e w)) = earnings E n := by
  intro e
  have hm (v : FinitePlace E) : (e v).mathlib = v := e.symm_apply_apply _
  rw [earnings]
  have hd : (↑(support n) : Set ℕ).PairwiseDisjoint (above E) := by
    intro p hp l hl hne
    exact disjoint_left.mpr fun v hv hw =>
      hne (prime_unique (support_cases h hp).1 (support_cases h hl).1 hv hw)
  rw [← sum_subset hs (f:=fun w => (e w).place.weight * net (localFlag h r hr q i (e w)))
    (fun w _ hw => by rw [net_support h hr q i _ (by rwa [hm]),mul_zero]),
    relevant,sum_biUnion hd]
  apply sum_congr rfl
  intro p hp
  apply sum_congr rfl
  intro w hw
  have he : (e w).resPrime.val = p :=
    prime_unique (e w).resPrime.prop (support_cases h hp).1 (mathlib_above _) (by rwa [hm])
  have hh := evaluate_net h hr q i (e w) (by rwa [he])
  rwa [he,hm] at hh

end
end Erdos364.Relative
