import JSP300.Score
namespace Erdos364.Sieve
open Erdos364.Score Real

noncomputable section
def fee2 (m : ℕ) : ℝ := if m = 2 then 0.54 else if m = 3 then 0.76 else 0.16
def fee3 (m : ℕ) : ℝ := if m = 0 then 2.021 else 0.91
def fee (p m : ℕ) : ℝ :=
  (if p = 2 then fee2 m else 0) + (if p = 3 then fee3 m else 0)

private lemma two_gain : 0.84529 * 2 ≤ gain 2 := by
  unfold gain
  rw [show (2:ℝ)^2-1=3 by norm_num,le_div_iff₀ (by positivity)]
  linarith [root_bounds.1]

private lemma high_gain (m : ℝ) (hm : 3 ≤ m) : 1.0226*m ≤ gain m := by
  have hs := Real.sq_sqrt (show 0 ≤ m^2-1 by nlinarith)
  have hl : 0.942805*m ≤ √(m^2-1) := by
    nlinarith [Real.sqrt_nonneg (m^2-1), sq_nonneg (m-3)]
  unfold gain
  rw [le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left root_bounds.2.le (show 0 ≤ m by linarith)]

private lemma three_gain (m : ℝ) (hm : 4 ≤ m) : 1.08*m ≤ gain m := by
  have hs := Real.sq_sqrt (show 0 ≤ m^2-1 by nlinarith)
  have hl : 0.968*m ≤ √(m^2-1) := by
    nlinarith [Real.sqrt_nonneg (m^2-1),sq_nonneg (m-4)]
  unfold gain
  rw [le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left root_bounds.2.le (show 0 ≤ m by linarith)]

theorem local_sieve (p m : ℕ) (hm : 2 ≤ m ∨ (p = 3 ∧ m = 0)) :
    0.84529*m + 0.5319*(↑(m%2 : ℕ) : ℝ) ≤ localGain p m + fee p m := by
  rcases hm with hm|⟨rfl,rfl⟩
  · have ho : (↑(m%2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : m%2 ≤ 1)
    have hs : (1.15469:ℝ) ≤ 2 / √3 := by
      rw [le_div_iff₀ (by positivity)]
      linarith [root_bounds.2]
    by_cases h : p = 2
    · subst p
      have hh : (2:ℝ) ≤ m := by exact_mod_cast hm
      have ht := mul_le_mul_of_nonneg_left hs (by linarith : (0:ℝ) ≤ m-1)
      by_cases h2 : m = 2
      · subst m; norm_num [localGain,fee,fee2]; linarith
      by_cases h3 : m = 3
      · subst m; norm_num [localGain,fee,fee2]; linarith
      by_cases h4 : m = 4
      · subst m; norm_num [localGain,fee,fee2]; linarith
      have : (5:ℝ) ≤ m := by exact_mod_cast (by omega : 5 ≤ m)
      norm_num [localGain,fee,fee2,h2,h3]
      linarith
    by_cases g : p = 3
    · subst p
      have hn : m ≠ 0 := by omega
      norm_num [localGain,fee,fee3,hn]
      rcases hm.eq_or_lt with he|hl
      · subst m; norm_num; linarith [two_gain]
      have : (3:ℝ) ≤ m := by exact_mod_cast hl
      linarith [three_gain (2*(m-1:ℝ)) (by linarith)]
    simp only [localGain,fee,h,g,ite_false]
    rcases hm.eq_or_lt with he|hl
    · subst m; norm_num; linarith [two_gain]
    have : (3:ℝ) ≤ m := by exact_mod_cast hl
    linarith [high_gain m this]
  · norm_num [localGain,fee,fee3]
    have hh : (7:ℝ) / √3 ≤ 4.042 := by
      rw [div_le_iff₀ (by positivity)]
      linarith [root_bounds.1]
    linarith

theorem lower_sieve {n a b : ℕ} (h : Triple n) (f : Rep n a b) :
    0.84529*log n + 0.5319*log b ≤
      total n + fee2 (n.factorization 2)*log 2 + fee3 (n.factorization 3)*log 3 := by
  have hn := Nat.zero_lt_one.trans h.big
  have hsub : n.primeFactors ⊆ support n := Finset.subset_insert _ _
  have hsub' : b.primeFactors ⊆ support n := by
    apply Finset.Subset.trans _ hsub
    apply Nat.primeFactors_mono _ hn.ne'
    rw [f.eq]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 3 ≠ 0)) _
  have h2 : 2 ∈ support n := hsub (Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, dvd_trans (by decide : 2 ∣ 4) h.four, hn.ne'⟩)
  have h3 : 3 ∈ support n := Finset.mem_insert_self _ _
  have hs : (∑ p ∈ support n, fee p (n.factorization p)*log p) =
      fee2 (n.factorization 2)*log 2 + fee3 (n.factorization 3)*log 3 := by
    simp [fee,add_mul,ite_mul,Finset.sum_add_distrib,h2,h3]
  rw [add_assoc,←hs,expand hsub,expand hsub',total,Finset.mul_sum,
    Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  have aux : p.Prime ∧ (2 ≤ n.factorization p ∨ (p = 3 ∧ n.factorization p = 0)) := by
    by_cases hm : p ∈ n.primeFactors
    · have H := Nat.mem_primeFactors.mp hm
      exact ⟨H.1,.inl ((H.1.pow_dvd_iff_le_factorization hn.ne').mp
        (powerful_iff.mp h.mid p H.1 H.2.1))⟩
    · have e : p = 3 := (Finset.mem_insert.mp hp).resolve_right hm
      exact ⟨e.symm ▸ Nat.prime_three,.inr ⟨e,Finsupp.notMem_support_iff.mp hm⟩⟩
  rw [f.parity,←mul_assoc,←mul_assoc,←add_mul,←add_mul]
  exact mul_le_mul_of_nonneg_right (local_sieve p _ aux.2)
    (log_nonneg (by exact_mod_cast aux.1.pos))

theorem budget {n a b : ℕ} (frame : FrameEstimate) (h : Triple n) (f : Rep n a b)
    (hl : 27.4 ≤ log n) :
    0.34258*log a + 1.04577*log b ≤
      10.607 + fee2 (n.factorization 2)*log 2 + fee3 (n.factorization 3)*log 3 := by
  have hpa := f.apos
  have hpb := f.bpos
  have hn : log n = 2*log a + 3*log b := by
    rw [f.eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,log_mul (by positivity) (by positivity),
      log_pow,log_pow]; norm_num
  linarith only [hn,lower_sieve h f,upper h frame hl]
end
end Erdos364.Sieve
