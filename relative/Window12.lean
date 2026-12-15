import Window400
import JSP300.Sieve12

namespace Erdos364.Relative
open Erdos364.Finite Sieve

theorem kernel12 {n a b : ℕ} (ht : Triple n) (f : Rep n a b) : b < 4096 :=
  cap12 Three.budget frame ht f

theorem remaining12 (hl : Block 5 257) (hr : Block 400 4096) :
    ¬ ∃ n : ℕ, Nat.Powerful n ∧ Nat.Powerful (n+1) ∧ Nat.Powerful (n+2) := by
  apply Square.conditional12 comparison Three.budget no_square
  intro n a b ht f hb hu
  exact join first_three (join hl (join window400 hr)) b hb hu ht f (Mid.fine_bound budget14 ht f)

end Erdos364.Relative

#print axioms Erdos364.Relative.kernel12
#print axioms Erdos364.Relative.remaining12
#check Erdos364.Relative.remaining12
