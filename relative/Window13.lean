import Window300
import JSP300.Sieve13

namespace Erdos364.Relative
open Erdos364.Finite Sieve

theorem kernel13 {n a b : ℕ} (ht : Triple n) (f : Rep n a b) : b < 8192 :=
  cap13 budget14 frame ht f

theorem remaining13 (hl : Block 2 257) (hr : Block 300 8192) :
    ¬ ∃ n : ℕ, Nat.Powerful n ∧ Nat.Powerful (n+1) ∧ Nat.Powerful (n+2) := by
  apply Square.conditional13 comparison budget14 no_square
  intro n a b ht f hb hu
  exact join hl (join window300 hr) b hb hu ht f (Mid.fine_bound budget14 ht f)

end Erdos364.Relative

#print axioms Erdos364.Relative.kernel13
#print axioms Erdos364.Relative.remaining13
#check Erdos364.Relative.remaining13
