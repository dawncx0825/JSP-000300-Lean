import JSP300.LiftRows

namespace Erdos364.Lift.Job

/-- One base-2^36 digit for each residue modulo b. All inverses are
validated by fast, so the width only affects completeness. -/
def packed (J : Job) : ℕ → ℕ → ℕ → Bool
  | _, 0, _ => true
  | i, k+1, w =>
    fast J.b J.T J.H J.g J.m J.C J.L J.f J.k J.p J.q i (w%68719476736) &&
    J.packed (i+1) k (w/68719476736)

theorem unpack (J : Job) {i n w : ℕ} (ok : J.packed i n w = true) : J.Rows i (i+n) := by
  intro r hl hu
  induction n generalizing i w with
  | zero => omega
  | succ k ih =>
    rw [packed,Bool.and_eq_true] at ok
    rcases hl.eq_or_lt with h|h
    · exact ⟨_,h ▸ ok.1⟩
    exact ih ok.2 h (by omega)

end Erdos364.Lift.Job
