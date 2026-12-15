import JSP300.Partition
import JSP300.LiftRun258
import JSP300.SieveHeads258

namespace Erdos364.Finite
open Sieve.Approx.Band

theorem block258 (budget : Three.Budget) : Block 258 270 := by
  intro b hl hu n a ht hf hh
  obtain ⟨c,d,hs⟩ := decompose (by omega : 0 < n+1) ht.right
  rcases le_or_gt d (threshold b) with hd|hd
  · exact Heads258.checked hl hu hf.sf ht hf hs hh hd
  interval_cases b
  · exact Lift.B258.checked budget ht hf hs hh hd
  · exact Lift.B259.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=260) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=261) (by decide) (by decide) ht hf hh
  · exact Lift.B262.checked budget ht hf hs hh hd
  · exact Lift.B263.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=264) (by decide) (by decide) ht hf hh
  · exact Lift.B265.checked budget ht hf hs hh hd
  · exact Lift.B266.checked budget ht hf hs hh hd
  · exact Lift.B267.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=268) (by decide) (by decide) ht hf hh
  · exact Lift.B269.checked budget ht hf hs hh hd

end Erdos364.Finite
#print axioms Erdos364.Finite.block258
#check Erdos364.Finite.block258
