import Window12
import JSP300.PartitionEarly

namespace Erdos364.Relative
open Erdos364.Finite

theorem first_ten : Block 2 10 := join first_three (early Three.budget)

theorem remaining10 (hl : Block 10 257) (hr : Block 400 4096) :
    ¬ ∃ n : ℕ, Nat.Powerful n ∧ Nat.Powerful (n + 1) ∧ Nat.Powerful (n + 2) :=
  remaining12 (join (early Three.budget) hl) hr

end Erdos364.Relative
#print axioms Erdos364.Relative.first_ten
#print axioms Erdos364.Relative.remaining10
#check Erdos364.Relative.remaining10
