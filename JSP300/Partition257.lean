import JSP300.Partition
import JSP300.SieveHead257
import JSP300.CubicCase257

namespace Erdos364.Finite

theorem case257 : Exclude 257 := by
  apply pair (T:=131072)
  · intro n a c d ht f s hh hd
    exact Sieve.Approx.Band.Head257.checked ht f s hh hd
  · intro n a c d ht f s hh hd
    exact Lift.Case257.checked ht f s hh hd

theorem split257 {u : ℕ} (hl : Block 2 257) (hr : Block 258 u) : Block 2 u :=
  join hl (join (one case257) hr)

end Erdos364.Finite

#print axioms Erdos364.Lift.cubic
#print axioms Erdos364.Lift.tail
#print axioms Erdos364.Finite.case257
#check Erdos364.Finite.case257
