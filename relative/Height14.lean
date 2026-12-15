import SharpHeight
import JSP300.Partition
import JSP300.Sieve14

namespace Erdos364.Relative
open Sieve

theorem tightened {n a b : ℕ} (h : Triple n) (f : Rep n a b) :
    n*b^3 < 2^(Mid.exponent b) := Mid.tight budget14 h f

theorem small_kernel {n a b : ℕ} (h : Triple n) (f : Rep n a b) :
    b < 16384 := cap14 budget14 frame h f

theorem radius109 {n a b : ℕ} (h : Triple n) (f : Rep n a b) :
    n*b^3 < 2^109 := by
  have he : Mid.exponent b ≤ 109 := Nat.sub_le _ _
  exact (tightened h f).trans_le (Nat.pow_le_pow_right (by decide) he)

theorem conditional14 (hc : Mid.FineCensus 16384) :
    ¬ ∃ n : ℕ, Nat.Powerful n ∧ Nat.Powerful (n+1) ∧ Nat.Powerful (n+2) :=
  Mid.conditional14 comparison budget14 hc

end Erdos364.Relative

#print axioms Erdos364.Relative.tightened
#print axioms Erdos364.Relative.radius109
#print axioms Erdos364.Relative.small_kernel
#print axioms Erdos364.Relative.conditional14
#check Erdos364.Relative.radius109
#check Erdos364.Relative.small_kernel
#check Erdos364.Relative.conditional14
