import JSP300.LongForm

namespace Erdos364.Long

/-- Conservative sign pruning. Fuel exhaustion always fails. -/
def check (limit : ℕ) (accept : ℕ → Bool) : ℕ → Norm → Form → Bool
  | 0, _, _ => false
  | l+1, q, f =>
    if q.eval 1 1 > limit ∨ f.good = true ∨ f.neg.good = true then true
    else ((f.eval 1 1).natAbs != 1 || accept (q.eval 1 1)) &&
      check limit accept l q.left f.left && check limit accept l q.right f.right

theorem complete {limit : ℕ} {accept : ℕ → Bool} {l : ℕ} {q : Norm} {f : Form}
    (hc : check limit accept l q f = true)
    {j k : ℕ} (hj : 0 < j) (hk : 0 < k) (hq : q.eval j k ≤ limit)
    (hf : (f.eval j k).natAbs = 1) : accept (q.eval j k) = true := by
  induction l generalizing q f j k with
  | zero => simp [check] at hc
  | succ l ih =>
    rw [check] at hc
    split at hc
    · rename_i h
      rcases h with h|h|h
      · exact False.elim (h.not_ge ((q.le hj hk).trans hq))
      · have := Form.large h (by exact_mod_cast hj : 0 < (j:ℤ)) (by exact_mod_cast hk : 0 < (k:ℤ))
        omega
      · have hh := Form.large h (by exact_mod_cast hj : 0 < (j:ℤ)) (by exact_mod_cast hk : 0 < (k:ℤ))
        rw [Form.neg_eval] at hh
        omega
    · simp only [Bool.and_eq_true] at hc
      rcases lt_trichotomy j k with he|he|he
      · obtain ⟨r,hr,hkr⟩ : ∃ r : ℕ, 0 < r ∧ k = j+r := ⟨k-j,by omega,by omega⟩
        subst k
        rw [← Norm.right_eval]
        exact ih hc.2 hj hr (by rwa [Norm.right_eval])
          (by rw [Form.right_eval,← Nat.cast_add]; exact hf)
      · subst k
        have hj1 : j = 1 := by exact_mod_cast diagonal (by positivity : 0 < (j:ℤ)) hf
        subst j
        simpa [show (f.eval 1 1).natAbs = 1 by simpa using hf] using hc.1.1
      · obtain ⟨r,hr,hjr⟩ : ∃ r : ℕ, 0 < r ∧ j = r+k := ⟨j-k,by omega,by omega⟩
        subst j
        rw [← Norm.left_eval]
        exact ih hc.1.2 hr hk (by rwa [Norm.left_eval])
          (by rw [Form.left_eval,← Nat.cast_add]; exact hf)

end Erdos364.Long
