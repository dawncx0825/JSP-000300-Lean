import JSP300.SieveCube
import JSP300.SieveScore
namespace Erdos364.Sieve
open Erdos364.Score Real
noncomputable section

theorem mod_nine {n a b : ℕ} (h : Triple n) (f : Rep n a b) (h3 : ¬ 3 ∣ n) :
    a%9=1 ∨ a%9=8 := by
  have h9 : n%9 = 1 ∨ n%9 = 8 := by
    have hl : 3 ∣ n-1 → 9 ∣ n-1 := powerful_iff.mp h.left 3 Nat.prime_three
    have hr : 3 ∣ n+1 → 9 ∣ n+1 := powerful_iff.mp h.right 3 Nat.prime_three
    omega
  have tab : ∀ i j : Fin 9,
      ((i.val^2*j.val^3)%9=1 ∨ (i.val^2*j.val^3)%9=8) →
      i.val=1 ∨ i.val=8 := by decide +kernel
  have e : ((a%9)^2*(b%9)^3)%9 = n%9 := by
    rw [f.eq,Nat.mul_mod,Nat.mul_mod (a^2),← Nat.pow_mod,← Nat.pow_mod]
  exact tab ⟨a%9,by omega⟩ ⟨b%9,by omega⟩ (by dsimp; rwa [e])

theorem two_in_a {n a b : ℕ} (f : Rep n a b) (he : n.factorization 2 = 2) :
    a%4=2 := by
  have hh : a.factorization 2 = 1 := by rw [f.val] at he; omega
  have hd := (Nat.prime_two.pow_dvd_iff_le_factorization f.apos.ne' (k:=1)).mpr hh.ge
  have hn : ¬ 2^2 ∣ a := by
    rw [Nat.prime_two.pow_dvd_iff_le_factorization f.apos.ne',hh]
    decide
  norm_num at hd hn
  omega

theorem three_in_two {n a b : ℕ} (f : Rep n a b) (he : n.factorization 2 = 3) :
    a%2=1 := by
  have hh : a.factorization 2=0 := by rw [f.val] at he; omega
  have hn : ¬ 2 ∣ a := by
    intro hd
    have hp := Nat.prime_two.factorization_pos_of_dvd f.apos.ne' hd
    omega
  omega

private lemma log2x3 {x i j k : ℕ} (hl : 2^i * 3^j ≤ x^k) :
    (i:ℝ)*log 2 + (j:ℝ)*log 3 ≤ (k:ℝ)*log x := by
  have h := log_le_log (by positivity : (0:ℝ)<2^i*3^j) (by exact_mod_cast hl : (2:ℝ)^i*3^j ≤ (x:ℝ)^k)
  rwa [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at h

private lemma lg {x m i j : ℕ} (h : m ≤ x) (he : m = 2^i*3^j) :
    (i:ℝ)*log 2 + (j:ℝ)*log 3 ≤ log x := by
  have hl := log2x3 (k:=1) (i:=i) (j:=j) (x:=x) (by simpa [←he] using h)
  simpa using hl

private lemma two_large {x : ℕ} (h : 10 ≤ x) :
    5*log 2 + log 3 ≤ 2*log x := by
  have hsq := Nat.pow_le_pow_left h 2
  have hl := log2x3 (k:=2) (i:=5) (j:=1) (x:=x) (by omega)
  norm_num at hl
  exact hl

private lemma log_exp {x k : ℕ} (h : 2^k ≤ x) : (k:ℝ)*log 2 ≤ log x := by
  simpa using lg h (i:=k) (j:=0) (by simp)

theorem window {n a b : ℕ} (frame : FrameEstimate) (h : Triple n) (f : Rep n a b) :
    b < 147456 ∧ (82944 ≤ b → ¬ 3 ∣ n) ∧
    (2^17 ≤ b → a=10 ∨ a=17 ∨ a=19) := by
  by_cases hb : b < 82944
  · omega
  have hbl := lg (Nat.le_of_not_gt hb) (i:=10) (j:=4) (by decide)
  norm_num at hbl
  have hl : 27.4 ≤ log n := by
    have hn : b^3 ≤ n := by
      rw [f.eq]
      exact Nat.le_mul_of_pos_left _ (pow_pos f.apos _)
    have hpb := f.bpos
    have hs := log_le_log (by positivity : (0:ℝ)<(b:ℝ)^3)
      (by exact_mod_cast hn : (b:ℝ)^3 ≤ n)
    rw [log_pow] at hs
    norm_num at hs
    linarith [Real.log_two_gt_d9,Real.log_three_gt_d9]
  have ha := (stronger_cap h f (Score.height frame h f)).1
  have H := budget frame h f hl
  have L2 := log_two_gt_d9
  have U2 := log_two_lt_d9
  have L3 := log_three_gt_d9
  have U3 := log_three_lt_d9
  have h3 : ¬3 ∣ n := by
    intro hd
    have h3p := Nat.prime_three.factorization_pos_of_dvd
      (Nat.zero_lt_one.trans h.big).ne' hd
    have h3f : fee3 (n.factorization 3) = 0.91 := by simp [fee3,h3p.ne']
    rw [h3f] at H
    have ha' : log 2 ≤ log a := log_le_log (by norm_num) (by exact_mod_cast ha)
    unfold fee2 at H
    split at H
    · linarith
    split at H
    · rename_i he
      have hm := three_in_two f he
      have ha3 : 3 ≤ a := by omega
      have ha'' : log 3 ≤ log a := log_le_log (by norm_num) (by exact_mod_cast ha3)
      linarith
    linarith
  have h3f : fee3 (n.factorization 3) = 2.021 :=
    by simp [fee3,Nat.factorization_eq_zero_of_not_dvd h3]
  rw [h3f] at H
  have hm := mod_nine h f h3
  have htop (hu : 147456 ≤ b) : 14*log 2 + 2*log 3 ≤ log b := by
    have := lg hu (i:=14) (j:=2) (by decide)
    norm_num at this
    exact this
  have hhi (hu : 2^17 ≤ b) : 17*log 2 ≤ log b := by
    have := log_exp hu
    norm_num at this
    exact this
  refine ⟨?_,fun _ => h3,?_⟩
  · by_contra! hh
    have := htop hh
    unfold fee2 at H
    split at H
    · rename_i he
      have hx := two_in_a f he
      linarith [two_large (show 10 ≤ a by omega)]
    split at H
    · rename_i he
      have hx := three_in_two f he
      have hh' := log_exp (show 2^4 ≤ a by omega)
      norm_num at hh'
      linarith
    have hh' := log_exp (show 2^3 ≤ a by omega)
    norm_num at hh'
    linarith
  · intro hh
    have := hhi hh
    unfold fee2 at H
    split at H
    · rename_i he
      have hx := two_in_a f he
      by_cases hh10 : a=10
      · exact Or.inl hh10
      have hh' := log_exp (show 2^4 ≤ a by omega)
      norm_num at hh'
      exfalso; linarith
    split at H
    · rename_i he
      have hx := three_in_two f he
      by_cases hh17 : a=17 ∨ a=19
      · exact Or.inr hh17
      have hh' := log_exp (show 2^5 ≤ a by omega)
      norm_num at hh'
      exfalso; linarith
    have hh' := log_exp (show 2^3 ≤ a by omega)
    norm_num at hh'
    exfalso; linarith

end
end Erdos364.Sieve
