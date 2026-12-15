import JSP300.FractionSector

namespace Erdos364.Fraction
open Long

/-- A zero bit splits at the mediant, a one bit consumes a direction bit
and two base-W digits. The returned suffix can certify the next cone. -/
def sector (T M W : ℕ) : ℕ → Norm → Form → ℕ → Option ℕ
  | 0, _, _, _ => none
  | l+1, q, f, w =>
    if q.eval 1 1 > M ∨ f.good = true ∨ f.neg.good = true then some w
    else if w%2 = 0 then
      if T < q.eval 1 1 ∧ (f.eval 1 1).natAbs = 1 then none
      else (sector T M W l q.left f.left (w/2)).bind (sector T M W l q.right f.right)
    else if test T M q f (w/2%2) (w/4%W) (w/4/W%W) then some (w/4/W/W)
    else none

theorem sector_sound {T M W l w z j k : ℕ} {q : Norm} {f : Form}
    (hj : 0 < j) (hk : 0 < k) (hp : j.Coprime k)
    (hl : T < q.eval j k) (hu : q.eval j k ≤ M) (hf : (f.eval j k).natAbs = 1)
    (ok : sector T M W l q f w = some z) : False := by
  induction l generalizing q f j k w z with
  | zero => simp [sector] at ok
  | succ l ih =>
    rw [sector] at ok
    split at ok
    · rename_i h
      rcases h with h|h|h
      · exact h.not_ge ((q.le hj hk).trans hu)
      · have := Form.large h (by exact_mod_cast hj : 0 < (j:ℤ)) (by exact_mod_cast hk : 0 < (k:ℤ))
        omega
      · have hh := Form.large h (by exact_mod_cast hj : 0 < (j:ℤ)) (by exact_mod_cast hk : 0 < (k:ℤ))
        rw [Form.neg_eval] at hh
        omega
    split at ok
    · split at ok
      · contradiction
      rename_i h
      obtain ⟨v,hleft,hright⟩ := Option.bind_eq_some_iff.mp ok
      rcases lt_trichotomy j k with he|he|he
      · obtain ⟨r,hr,hkr⟩ : ∃ r : ℕ, 0 < r ∧ k = j+r := ⟨k-j,by omega,by omega⟩
        subst k
        exact ih hj hr (Nat.coprime_self_add_right.mp hp) (by rwa [Norm.right_eval])
          (by rwa [Norm.right_eval]) (by rw [Form.right_eval,← Nat.cast_add]; exact hf) hright
      · subst k
        have hj1 : j = 1 := by exact_mod_cast diagonal (by positivity : 0 < (j:ℤ)) hf
        subst j
        exact h ⟨hl,by simpa using hf⟩
      · obtain ⟨r,hr,hjr⟩ : ∃ r : ℕ, 0 < r ∧ j = r+k := ⟨j-k,by omega,by omega⟩
        subst j
        exact ih hr hk (Nat.coprime_add_self_left.mp hp) (by rwa [Norm.left_eval])
          (by rwa [Norm.left_eval]) (by rw [Form.left_eval,← Nat.cast_add]; exact hf) hleft
    · split at ok
      · rename_i htest
        exact test_sound hj hk hp hl hu hf htest
      contradiction

end Erdos364.Fraction
