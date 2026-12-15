/-
The conversion from primes as a subtype to a sum over naturals follows
OpenAI math d8a83e95, OAI/NumberTheory/Beal/PrimeEstimate/Desmooth.lean,
Apache License 2.0.
-/
import PrimePsi
import OAI.NumberTheory.Beal.PrimeEstimate.Desmooth

namespace Erdos364.Relative.AP12
open Real ArithmeticFunction Chebyshev Finset OAI.NumberTheory.Beal.PrimeEstimate
open scoped Classical
noncomputable section

def twistedTheta (x : ℝ) := ∑ p ∈ primes x, sign p.val * Real.log p.val

lemma prime_sum (x : ℝ) (f : ℕ → ℝ) :
    ∑ p ∈ primes x, f p.val = ∑ n ∈ (Icc 1 ⌊exp x⌋₊).filter Nat.Prime, f n := by
  refine sum_bij (fun p _ => p.val) ?_ (fun _ _ _ _ e => Subtype.ext e) ?_
    (fun _ _ => rfl)
  · intro p hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨p.property.pos,
      Nat.le_floor ((log_le_iff_le_exp (by exact_mod_cast p.property.pos)).mp
        (mem_primes.mp hp))⟩, p.property⟩
  · intro p hp
    rcases mem_filter.mp hp with ⟨h,hp⟩
    exact ⟨⟨p,hp⟩, mem_primes.mpr ((log_le_iff_le_exp
      (show (0:ℝ) < p by exact_mod_cast hp.pos)).mpr
      ((Nat.le_floor_iff (exp_pos _).le).mp (mem_Icc.mp h).2)), rfl⟩

lemma th_real (x : ℝ) : th x = θ (exp x) := by
  rw [th,theta,← Finset.Icc_succ_left_eq_Ioc]
  exact prime_sum x (fun n => Real.log n)

lemma remove_powers (x : ℝ) :
    |twistedPsi x - twistedTheta x| ≤ ψ (exp x) - θ (exp x) := by
  let s := Icc 1 ⌊exp x⌋₊
  have ht : twistedTheta x = ∑ n ∈ s.filter Nat.Prime, coeff n := by
    unfold s twistedTheta
    rw [← prime_sum x coeff]
    apply sum_congr rfl
    intro p _
    rw [coeff,vonMangoldt_apply_prime p.prop]
  have ho : θ (exp x) = ∑ n ∈ s.filter Nat.Prime, Λ n := by
    unfold s
    rw [← th_real,th,← prime_sum x (fun n => Λ n)]
    apply sum_congr rfl
    intro p _
    rw [vonMangoldt_apply_prime p.prop]
  rw [ht,ho,twistedPsi,ordinary_eq,← sum_filter_add_sum_filter_not s Nat.Prime coeff,
    ← sum_filter_add_sum_filter_not s Nat.Prime (fun n => Λ n),
    add_sub_cancel_left,add_sub_cancel_left]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => coeff_bound n)

def doubled (S : Nat.Primes → Prop) (x : ℝ) :=
  2 * ∑ p ∈ (primes x).filter S, Real.log p.val

lemma small_or_sign (p : Nat.Primes) (hp2 : p.val ≠ 2) (hp3 : p.val ≠ 3) :
    split12 p ∨ inert12 p := by
  have h2 : ¬ 2 ∣ p.val := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two p.prop).mp h).symm
  have h3 : ¬ 3 ∣ p.val := fun h => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three p.prop).mp h).symm
  unfold split12 inert12
  omega

lemma compare_sums (x : ℝ) (S : Nat.Primes → Prop) (a : ℝ)
    (ha : (S = split12 ∧ a = 1) ∨ (S = inert12 ∧ a = -1)) :
    |doubled S x - (th x + a * twistedTheta x)| ≤ 3 := by
  let p2 : Nat.Primes := ⟨2,Nat.prime_two⟩
  let p3 : Nat.Primes := ⟨3,Nat.prime_three⟩
  let B : Finset Nat.Primes := {p2,p3}
  let f (p : Nat.Primes) := 2*(if S p then Real.log p.val else 0) -
    (Real.log p.val + a*(sign p.val * Real.log p.val))
  have hout (p : Nat.Primes) (hp : p ∉ B) : f p = 0 := by
    have h2 : p.val ≠ 2 := fun h => hp (by rw [show p = p2 from Subtype.ext h]; simp [B])
    have h3 : p.val ≠ 3 := fun h => hp (by rw [show p = p3 from Subtype.ext h]; simp [B])
    have hc := small_or_sign p h2 h3
    have hd : ¬(split12 p ∧ inert12 p) := by unfold split12 inert12; omega
    unfold f
    rw [sign_prime]
    rcases ha with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> split_ifs <;> first | ring1 | tauto
  have hin (p : Nat.Primes) (hp : p ∈ B) : |f p| ≤ Real.log p.val := by
    have h₂ : ¬split12 p := by
      rcases mem_insert.mp hp with hp|hp
      · rw [hp]; norm_num [split12,p2]
      · rw [mem_singleton.mp hp]; norm_num [split12,p3]
    have h₃ : ¬inert12 p := by
      rcases mem_insert.mp hp with hp|hp
      · rw [hp]; norm_num [inert12,p2]
      · rw [mem_singleton.mp hp]; norm_num [inert12,p3]
    have hs : ¬ S p := by rcases ha with ⟨rfl,_⟩|⟨rfl,_⟩ <;> assumption
    have hn : 0 ≤ Real.log p.val := log_nonneg (by exact_mod_cast p.prop.one_lt.le)
    simp [f,hs,sign_prime,h₂,h₃,abs_of_nonneg hn]
  have he : doubled S x - (th x + a * twistedTheta x) = ∑ p ∈ primes x, f p := by
    rw [doubled,sum_filter,th,twistedTheta,mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  rw [he]
  apply (abs_sum_le_sum_abs _ _).trans
  have ht : ∑ p ∈ primes x, |f p| = ∑ p ∈ (primes x ∩ B), |f p| := by
    symm
    refine sum_subset inter_subset_left ?_
    intro p hp h
    rw [hout p (fun h' => h (mem_inter.mpr ⟨hp,h'⟩)),abs_zero]
  rw [ht]
  refine (sum_le_sum (fun p hp => hin p (mem_inter.mp hp).2)).trans ?_
  apply (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun p _ _ =>
    log_nonneg (by exact_mod_cast p.prop.one_lt.le))).trans
  unfold B
  rw [sum_pair (by intro h; have := congrArg Subtype.val h; norm_num [p2,p3] at this : p2 ≠ p3)]
  change Real.log (↑(2:ℕ)) + Real.log (↑(3:ℕ)) ≤ 3
  push_cast
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]

end
end Erdos364.Relative.AP12
