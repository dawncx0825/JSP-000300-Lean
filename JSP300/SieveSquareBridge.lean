import JSP300.Sieve15
import JSP300.SieveSquare

namespace Erdos364.Sieve.Square
open Real

variable {a : ℕ}

private theorem sq_rep (ha : 1 < a) : Rep (a^2) a 1 :=
  ⟨by omega,by decide,squarefree_one,by simp⟩

private lemma power_left {m n : ℕ} (hc : m.Coprime n) (hp : Nat.Powerful (m*n)) :
    Nat.Powerful m := by
  apply powerful_iff.mpr
  intro p h hd
  exact ((hc.of_dvd_left hd).pow_left 2).dvd_of_dvd_mul_right
    (powerful_iff.mp hp p h (dvd_mul_of_dvd_left hd _))

theorem neighbor (h : Triple (a^2)) :
    1 < a ∧ 2 ∣ a ∧ Nat.Powerful (a-1) ∧ Nat.Powerful (a+1) := by
  have ha : 1 < a := by
    by_contra! hn
    exact h.big.not_ge (by simpa using Nat.pow_le_pow_left hn 2)
  have he := Nat.prime_two.dvd_of_dvd_pow (dvd_trans (by decide : 2 ∣ 4) h.four)
  have hcop : (a-1).Coprime (a+1) := by
    rw [show a+1=a-1+2 by omega,Nat.coprime_self_add_right,Nat.coprime_two_right]
    exact ⟨(a-1)/2,by omega⟩
  have eq : (a-1)*(a+1) = a^2-1 := by
    obtain ⟨x,rfl⟩ : ∃ x, a=x+1 := ⟨a-1,by omega⟩
    rw [Nat.add_sub_cancel,show (x+1)^2=x*(x+1+1)+1 by ring,Nat.add_sub_cancel]
  have hp : Nat.Powerful ((a-1)*(a+1)) := eq.symm ▸ h.left
  exact ⟨ha,he,power_left hcop hp,power_left hcop.symm (by rwa [mul_comm])⟩

private lemma log_cap (k : ℕ) (hk : 2^k ≤ a) : (k:ℝ)*log 2 ≤ log a := by
  have h := log_le_log (by positivity : (0:ℝ)<2^k) (by exact_mod_cast hk : (2:ℝ)^k ≤ a)
  rwa [log_pow] at h

theorem cap_bound (f : Score.FrameEstimate) (h : Triple (a^2)) : a < cap a := by
  have ha := (neighbor h).1
  have rep := sq_rep ha
  have hm3 : (a^2).factorization 2 ≠ 3 := by
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]; omega
  by_contra! hb
  have hs : 2^50 ≤ a := le_trans (show 2^50 ≤ cap a by unfold cap; split_ifs <;> decide) hb
  have hl : 27.4 ≤ log ((a^2:ℕ):ℝ) := by
    rw [Nat.cast_pow,log_pow]
    have hh := log_cap _ hs
    norm_num at hh ⊢
    linarith [log_two_gt_d9]
  have H := budget f h rep hl
  have h2 : fee2 ((a^2).factorization 2) ≤ if 4 ∣ a then 0.16 else 0.54 := by
    by_cases he : (a^2).factorization 2=2
    · have := two_in_a rep he
      rw [he,ite_eq_right (show ¬4 ∣ a by omega)]
      norm_num [fee2]
    · simp only [fee2,ite_eq_right he,ite_eq_right hm3]; split <;> norm_num
  have h3 : fee3 ((a^2).factorization 3) ≤ if 3 ∣ a then 0.91 else 2.021 := by
    by_cases hd : 3 ∣ a
    · have hm := Nat.prime_three.factorization_pos_of_dvd
        (pow_ne_zero 2 (by omega : a≠0)) (dvd_trans hd (dvd_pow_self _ (by decide : 2≠0)))
      rw [fee3,ite_eq_right hm.ne',ite_eq_left hd]
    · simp only [fee3,ite_eq_right hd]; split <;> norm_num
  have h2' := mul_le_mul_of_nonneg_right h2 (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  have h3' := mul_le_mul_of_nonneg_right h3 (log_nonneg (by norm_num : (1:ℝ) ≤ 3))
  unfold cap at hb
  have hc := log_cap _ hb
  split_ifs at hc h2' h3' <;> norm_num at hc H h2' h3' <;>
    linarith only [hc,H,h2',h3',log_two_gt_d9,log_two_lt_d9,log_three_lt_d9]

theorem extract (f : Score.FrameEstimate) (h : Triple (a^2)) :
    ∃ u v w z, Case a u v w z := by
  obtain ⟨ha,he,hl,hr⟩ := neighbor h
  obtain ⟨u,v,hu⟩ := decompose (by omega) hl
  obtain ⟨w,z,hw⟩ := decompose (by omega) hr
  refine ⟨u,v,w,z,h,ha,he,cap_bound f h,?_,hu,hw⟩
  by_cases hd : 3 ∣ a
  · exact .inl hd
  exact .inr (mod_nine h (sq_rep ha) (fun hh => hd (Nat.prime_three.dvd_of_dvd_pow hh)))

theorem noSquare {T : ℕ} (f : Score.FrameEstimate) (hh : Head T) (ht : Tail T) :
    NoSquare := by
  intro a h
  obtain ⟨u,v,w,z,hc⟩ := extract f h
  by_cases hl : v ≤ T ∧ z ≤ T
  · exact hh _ _ _ _ _ hc hl.1 hl.2
  exact ht _ _ _ _ _ hc (by omega)

def Others (top : ℕ) : Prop :=
  ∀ n a b, Triple n → Rep n a b → 1 < b → b < top → False

theorem conditional (cmp : Score.Comparison) (sq : NoSquare) (other : Others (2^15)) :
    ¬ ∃ n : ℕ, Nat.Powerful n ∧ Nat.Powerful (n+1) ∧ Nat.Powerful (n+2) := by
  intro bad
  obtain ⟨n,h⟩ := centered.mp bad
  obtain ⟨a,b,rep⟩ := decompose (Nat.zero_lt_one.trans h.big) h.mid
  rcases (show 1 ≤ b from rep.bpos).eq_or_lt with he|hl
  · have eq : n = a^2 := by simpa [← he] using rep.eq
    exact sq a (eq ▸ h)
  · exact other _ _ _ h rep hl
      (cap15 (Score.frame_of_interval (Score.interval_of_comparison cmp)) h rep)

end Erdos364.Sieve.Square
