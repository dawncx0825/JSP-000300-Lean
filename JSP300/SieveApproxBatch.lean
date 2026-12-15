import JSP300.SieveApproxGeneral
import JSP300.SieveApproxMasks

namespace Erdos364.Sieve.Approx.Band

/-- One list element is a step count and a packed sequence of rational witnesses.
Each element verifies width rows except for the possibly shorter last element. -/
def batch (K H step width : ℕ) (skip : ℕ → Bool) : ℕ → ℕ → List (ℕ × ℕ) → Bool
  | _, size, [] => size == 0
  | lo, size, (n,w)::xs =>
    let k := min width size
    let m := if lo=0 then K.sqrt+1 else 1
    stream (Unit.failed K) K H step (step*(lo+k)) skip n (1+step*lo) m w &&
      batch K H step width skip (lo+k) (size-k) xs

theorem batch_sound {K H step width lo size : ℕ} {skip : ℕ → Bool} {xs : List (ℕ × ℕ)}
    (hs : 0 < step) (hp : skips K skip) (h : batch K H step width skip lo size xs = true) :
    Block K H step lo size := by
  induction xs generalizing lo size with
  | nil =>
    simp only [batch,beq_iff_eq] at h
    intro a c i hi
    omega
  | cons entry xs ih =>
    obtain ⟨n,w⟩ := entry
    simp only [batch,Bool.and_eq_true] at h
    obtain ⟨h1,h2⟩ := h
    let k := min width size
    have hfirst : Block K H step lo k := by
      by_cases hl : lo=0
      · subst lo
        rw [ite_eq_left (show (0:ℕ)=0 by rfl)] at h1
        simp only [zero_add,mul_zero,add_zero] at h1
        exact initial (m:=K.sqrt+1) hs hp (by omega) (by simpa using Nat.sqrt_le' K) h1
      · rw [ite_eq_right hl] at h1
        exact of_stream hs hp h1
    have hh : Block K H step lo (k+(size-k)) := join hfirst (ih h2)
    have hk : k + (size-k) = size := by have := min_le_right width size; unfold k; omega
    rw [← hk]
    exact @hh

theorem pruned {b P H step width lo size : ℕ} {xs ys : Masks.Table}
    {ws : List (ℕ × ℕ)} (hx : Masks.Certified xs) (hy : Masks.Certified ys)
    (hp : Masks.product b ys = P) (hd : (xs.all fun r => b%r.1 == 0) = true)
    (hs : 0 < step)
    (h : batch (b^3) H step width (Masks.skip P b xs) lo size ws = true) :
    Block (b^3) H step lo size := by
  exact batch_sound hs (by intro a c d he; exact Masks.sound hx hy hp hd he) h

#print axioms pruned
end Erdos364.Sieve.Approx.Band
