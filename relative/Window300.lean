import Finite364
import ThreeIndex
import JSP300.Partition258
import JSP300.Partition270

namespace Erdos364.Relative
open Erdos364.Finite

theorem window300 : Block 257 300 :=
  join (one case257) (join (block258 Three.budget) (block270 Three.budget))

theorem remaining300 (hl : Block 2 257) (hr : Block 300 16384) :
    ¬ ∃ n : ℕ, Nat.Powerful n ∧ Nat.Powerful (n+1) ∧ Nat.Powerful (n+2) :=
  remaining (join hl (join window300 hr))

end Erdos364.Relative

#print axioms Erdos364.Relative.window300
#print axioms Erdos364.Relative.remaining300
#check Erdos364.Relative.remaining300
