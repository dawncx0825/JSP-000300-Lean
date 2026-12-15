import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Erdos364.Long

/-- Integral binary forms in the two remaining possible degrees. -/
inductive Form
  | quad (a b c : ℤ)
  | cube (a b c d : ℤ)

def Form.eval (f : Form) (j k : ℤ) : ℤ :=
  match f with
  | .quad a b c => a*j^2 + 2*b*j*k + c*k^2
  | .cube a b c d => a*j^3 + 3*b*j^2*k + 3*c*j*k^2 + d*k^3

def Form.left : Form → Form
  | .quad a b c => .quad a (a+b) (a+2*b+c)
  | .cube a b c d => .cube a (a+b) (a+2*b+c) (a+3*b+3*c+d)

def Form.right : Form → Form
  | .quad a b c => .quad (a+2*b+c) (b+c) c
  | .cube a b c d => .cube (a+3*b+3*c+d) (b+2*c+d) (c+d) d

theorem Form.left_eval (f : Form) (j k : ℤ) : f.left.eval j k = f.eval (j+k) k := by
  cases f <;> simp only [left,eval] <;> ring

theorem Form.right_eval (f : Form) (j k : ℤ) : f.right.eval j k = f.eval j (j+k) := by
  cases f <;> simp only [right,eval] <;> ring

def Form.neg : Form → Form
  | .quad a b c => .quad (-a) (-b) (-c)
  | .cube a b c d => .cube (-a) (-b) (-c) (-d)

theorem Form.neg_eval (f : Form) (j k : ℤ) : f.neg.eval j k = -f.eval j k := by
  cases f <;> simp only [neg,eval] <;> ring

def Form.good : Form → Bool
  | .quad a b c => decide (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 2 ≤ a+2*b+c)
  | .cube a b c d => decide (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ 2 ≤ a+3*b+3*c+d)

private lemma term {x y : ℤ} (hx : 0 ≤ x) (hy : 0 < y) : x ≤ x*y := by
  simpa using mul_le_mul_of_nonneg_left (show 1 ≤ y from hy) hx

lemma Form.large {f : Form} (hf : f.good = true) {j k : ℤ} (hj : 0 < j) (hk : 0 < k) :
    2 ≤ f.eval j k := by
  cases f with
  | quad a b c =>
    obtain ⟨ha,hb,hc,h⟩ := of_decide_eq_true hf
    simp only [eval]
    linarith only [h,term ha (by positivity : 0 < j^2), term hb (by positivity : 0 < j*k),
      term hc (by positivity : 0 < k^2)]
  | cube a b c d =>
    obtain ⟨ha,hb,hc,hd,h⟩ := of_decide_eq_true hf
    simp only [eval]
    linarith only [h,term ha (by positivity : 0 < j^3), term hb (by positivity : 0 < j^2*k),
      term hc (by positivity : 0 < j*k^2), term hd (by positivity : 0 < k^3)]

theorem diagonal {f : Form} {k : ℤ} (hk : 0 < k) (he : (f.eval k k).natAbs = 1) :
    k = 1 := by
  have hd : k ∣ f.eval k k := by
    cases f with
    | quad a b c => exact ⟨(a+2*b+c)*k, by simp only [Form.eval]; ring⟩
    | cube a b c d => exact ⟨(a+3*b+3*c+d)*k^2, by simp only [Form.eval]; ring⟩
  have : k ∣ 1 := by
    rcases (show f.eval k k = 1 ∨ f.eval k k = -1 by omega) with h | h
    · rwa [h] at hd
    · simpa [h] using hd
  have := Int.le_of_dvd (by decide : (0:ℤ) < 1) this
  omega

structure Norm where
  a : ℕ
  b : ℕ
  c : ℕ

def Norm.eval (q : Norm) (j k : ℕ) := q.a*j^2 + 2*q.b*j*k + q.c*k^2
def Norm.left (q : Norm) : Norm := ⟨q.a,q.a+q.b,q.eval 1 1⟩
def Norm.right (q : Norm) : Norm := ⟨q.eval 1 1,q.b+q.c,q.c⟩

lemma Norm.left_eval (q : Norm) (j k : ℕ) : q.left.eval j k = q.eval (j+k) k := by
  simp [left,eval]; ring

lemma Norm.right_eval (q : Norm) (j k : ℕ) : q.right.eval j k = q.eval j (j+k) := by
  simp [right,eval]; ring

lemma Norm.le {j k : ℕ} (q : Norm) (hj : 0 < j) (hk : 0 < k) :
    q.eval 1 1 ≤ q.eval j k := by
  unfold eval
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hj _))
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ hj) hk))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk _))

end Erdos364.Long
