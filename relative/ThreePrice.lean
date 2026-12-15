import ThreeFits
import SharpBridge

namespace Erdos364.Relative.Three
open NumberField Real OAI.NumberTheory.Transcendence.Arith
open Stability CoverField OAI.NumberTheory.Beal.RelativeBound OAI.NumberTheory.Beal.Weighted
open scoped Classical

noncomputable section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] {n : ℕ} {r : 𝓞 F}

def bonus (p : Nat.Primes) : ℝ := if p.val = 3 then band.width*(log 3/2) else 0

theorem bonus_total (E : Type) [Field E] [NumberField E] :
    Total (fun v : FinPlace E => bonus v.resPrime) (band.width*(log 3/2)) := by
  let p : Nat.Primes := ⟨3,Nat.prime_three⟩
  have hs : Function.support bonus ⊆ ({p} : Set Nat.Primes) := by
    intro q hq
    apply Subtype.ext
    by_contra hn
    exact hq (ite_eq_right hn)
  have ht := total_resPrime E ((Set.finite_singleton p).subset hs)
  rw [finsum_eq_single _ p (by
    intro q hq
    exact ite_eq_right (fun h => hq (Subtype.ext h)))] at ht
  exact ht

theorem summand_total (A : Input F E) :
    Total (summand A) (wsum (summand A)) := by
  obtain ⟨s,h⟩ := exists_covers A
  apply total_wsum'
  refine s.finite_toSet.eventually_cofinite_notMem.mono ?_
  intro v hv
  have hf := h.flag v hv
  have hz := net_zero (A.flag v) hf
  rw [net,hf.1,zero_mul,sub_zero] at hz
  simp [summand,hz,hf.1,h.delta v hv]

omit [Algebra F E] in
theorem reset_price (h : Triple n) (h27 : 27 ∣ (n-1)*(n+1))
    (hr : r^2 = 3) (q : E) (i : FinitePlace E → Fin 12) (v : FinPlace E) :
    (localFlag h r hr q i v).psi + bonus v.resPrime =
      (reset (localFlag h r hr q i v) v.resPrime).psi := by
  by_cases hp : v.resPrime.val = 3
  · have hd : ¬v.resPrime.val ∣ n := by rw [hp]; exact not_dvd h h27
    rw [Flag.psi,Flag.psi,psi,psi]
    change Stability.psi (localC n v.resPrime) (localD n v.resPrime) (localW n v.resPrime) +
      bonus v.resPrime = Stability.psi (localC n v.resPrime)
        (if v.resPrime.val = 3 then 0 else localD n v.resPrime) (localW n v.resPrime)
    simp only [localC,localD,localW,bonus,ite_eq_right hd,ite_eq_left hp,inactive_score]
    simp only [hp,Nat.cast_ofNat,width,min_self]
    rw [min_eq_right (by linarith [log_three_gt_d9])]
    ring
  · have he (f : Flag F) : reset f v.resPrime = f := by simp only [reset,ite_eq_right hp]
    rw [he,bonus,ite_eq_right hp,add_zero]

theorem at_bound {θ : ℝ} (h : Triple n) (h27 : 27 ∣ (n-1)*(n+1))
    (hr : r^2 = 3) (q : E) (i : FinitePlace E → Fin 12)
    (A : Input F E) (hf : A.flag = localFlag h r hr q i) (ha : Admits A)
    (hb : (patch A ha).AtBound θ) : A.AtBound (θ - log 3/8) := by
  have he : wsum (summand (patch A ha)) = wsum (summand A) + band.width*(log 3/2) := by
    apply Total.eq
    apply ((summand_total A).add (bonus_total E)).congr
    intro v
    have hh : (A.flag v).psi + bonus v.resPrime = (reset (A.flag v) v.resPrime).psi := by
      rw [hf]; exact reset_price h h27 hr q i v
    change (A.flag v).psi + 2*band.width*A.δ v - 2*(A.flag v).w*A.flatS v + bonus v.resPrime =
      (reset (A.flag v) v.resPrime).psi + 2*band.width*A.δ v - 2*(A.flag v).w*A.flatS v
    rw [← hh]
    ring
  change wsum (summand (patch A ha)) ≤ band.width*(A.flatJ + band.len + log 12 + 4*θ) at hb
  change wsum (summand A) ≤ band.width*(A.flatJ + band.len + log 12 + 4*(θ-log 3/8))
  rw [he] at hb
  linear_combination hb

end
end Erdos364.Relative.Three
