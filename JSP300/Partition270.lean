import JSP300.Partition
import JSP300.LiftRun270
import JSP300.SieveHeads270

namespace Erdos364.Finite
open Sieve.Approx.Band

theorem block270 (budget : Three.Budget) : Block 270 300 := by
  intro b hl hu n a ht hf hh
  obtain ⟨c,d,hs⟩ := decompose (by omega : 0 < n+1) ht.right
  rcases le_or_gt d (threshold b) with hd|hd
  · exact Heads270.checked hl hu hf.sf ht hf hs hh hd
  interval_cases b
  · exact squareFactor (p:=3) (b:=270) (by decide) (by decide) ht hf hh
  · exact Lift.B271.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=272) (by decide) (by decide) ht hf hh
  · exact Lift.B273.checked budget ht hf hs hh hd
  · exact Lift.B274.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=275) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=276) (by decide) (by decide) ht hf hh
  · exact Lift.B277.checked budget ht hf hs hh hd
  · exact Lift.B278.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=279) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=280) (by decide) (by decide) ht hf hh
  · exact Lift.B281.checked budget ht hf hs hh hd
  · exact Lift.B282.checked budget ht hf hs hh hd
  · exact Lift.B283.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=284) (by decide) (by decide) ht hf hh
  · exact Lift.B285.checked budget ht hf hs hh hd
  · exact Lift.B286.checked budget ht hf hs hh hd
  · exact Lift.B287.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=288) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=17) (b:=289) (by decide) (by decide) ht hf hh
  · exact Lift.B290.checked budget ht hf hs hh hd
  · exact Lift.B291.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=292) (by decide) (by decide) ht hf hh
  · exact Lift.B293.checked budget ht hf hs hh hd
  · exact squareFactor (p:=7) (b:=294) (by decide) (by decide) ht hf hh
  · exact Lift.B295.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=296) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=297) (by decide) (by decide) ht hf hh
  · exact Lift.B298.checked budget ht hf hs hh hd
  · exact Lift.B299.checked budget ht hf hs hh hd

end Erdos364.Finite
#print axioms Erdos364.Finite.block270
#check Erdos364.Finite.block270
