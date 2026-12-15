import Window13
import JSP300.PartitionSmall

namespace Erdos364.Relative
open Erdos364.Finite

theorem first_three : Block 2 5 := block2 Three.budget

theorem remaining5 (hl : Block 5 257) (hr : Block 300 8192) :
    ¬ ∃ n : ℕ, Nat.Powerful n ∧ Nat.Powerful (n+1) ∧ Nat.Powerful (n+2) :=
  remaining13 (join first_three hl) hr

end Erdos364.Relative
#print axioms Erdos364.Relative.first_three
#print axioms Erdos364.Relative.remaining5
#check Erdos364.Relative.remaining5
