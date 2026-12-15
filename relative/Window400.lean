import Window5
import JSP300.Partition300

namespace Erdos364.Relative
open Erdos364.Finite

theorem window400 : Block 257 400 := join window300 (block300 Three.budget)

theorem remaining400 (hl : Block 5 257) (hr : Block 400 8192) :
    ¬ ∃ n : ℕ, Nat.Powerful n ∧ Nat.Powerful (n+1) ∧ Nat.Powerful (n+2) :=
  remaining5 hl (join (block300 Three.budget) hr)

end Erdos364.Relative
#print axioms Erdos364.Relative.window400
#print axioms Erdos364.Relative.remaining400
#check Erdos364.Relative.remaining400
