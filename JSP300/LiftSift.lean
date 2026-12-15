import Mathlib.Data.Nat.Sqrt

namespace Erdos364.Lift.Sift

/-- Early rejections for the square quotient, valid for any modulus. -/
def possible (k w n : ℕ) : Bool := w.testBit (n%k)

private theorem covered {k w : ℕ} (hk : 0 < k)
    (ok : ∀ j : Fin k, possible k w (j.val^2) = true) (a : ℕ) :
    possible k w (a^2) = true := by
  unfold possible
  rw [Nat.pow_mod]
  exact ok ⟨a%k,Nat.mod_lt a hk⟩

private theorem hit64 (a : ℕ) : possible 64 0x202021202030213 (a^2) = true :=
  covered (by decide) (by decide +kernel) a

private theorem hit63 (a : ℕ) : possible 63 0x402483012450293 (a^2) = true :=
  covered (by decide) (by decide +kernel) a

private theorem hit65 (a : ℕ) : possible 65 0x1218a019866014613 (a^2) = true :=
  covered (by decide) (by decide +kernel) a

private theorem hit187 (a : ℕ) : possible 187 0x20847402d0103900288c1d02242206d18a2845606018213 (a^2) = true :=
  covered (by decide) (by decide +kernel) a

private theorem hit437 (a : ℕ) : possible 437 0x8c58019a08532150242bc10451808926052242084016100870211a680305802020a10415c280ac80131b0a6220144c2809807810253 (a^2) = true :=
  covered (by decide) (by decide +kernel) a

def square (n : ℕ) : Bool :=
  possible 64 0x202021202030213 n &&
  possible 63 0x402483012450293 n &&
  possible 65 0x1218a019866014613 n &&
  possible 187 0x20847402d0103900288c1d02242206d18a2845606018213 n &&
  possible 437 0x8c58019a08532150242bc10451808926052242084016100870211a680305802020a10415c280ac80131b0a6220144c2809807810253 n && n.sqrt ^ 2 == n

theorem hit (a : ℕ) : square (a^2) = true := by
  simp only [square,hit64,hit63,hit65,hit187,hit437,Nat.sqrt_eq',beq_self_eq_true,Bool.and_self]

end Erdos364.Lift.Sift
#print axioms Erdos364.Lift.Sift.hit
