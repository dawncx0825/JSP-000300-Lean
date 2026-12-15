import JSP300.Partition
import JSP300.LiftRun400
import JSP300.SieveHeads400

namespace Erdos364.Finite
open Sieve.Approx.Band

theorem block400 (budget : Three.Budget) : Block 400 500 := by
  intro b hl hu n a ht hf hh
  obtain ⟨c,d,hs⟩ := decompose (by omega : 0 < n+1) ht.right
  rcases le_or_gt d (threshold b) with hd|hd
  · exact Heads400.checked hl hu hf.sf ht hf hs hh hd
  interval_cases b
  · exact squareFactor (p:=2) (b:=400) (by decide) (by decide) ht hf hh
  · exact Lift.B401.checked budget ht hf hs hh hd
  · exact Lift.B402.checked budget ht hf hs hh hd
  · exact Lift.B403.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=404) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=405) (by decide) (by decide) ht hf hh
  · exact Lift.B406.checked budget ht hf hs hh hd
  · exact Lift.B407.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=408) (by decide) (by decide) ht hf hh
  · exact Lift.B409.checked budget ht hf hs hh hd
  · exact Lift.B410.checked budget ht hf hs hh hd
  · exact Lift.B411.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=412) (by decide) (by decide) ht hf hh
  · exact Lift.B413.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=414) (by decide) (by decide) ht hf hh
  · exact Lift.B415.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=416) (by decide) (by decide) ht hf hh
  · exact Lift.B417.checked budget ht hf hs hh hd
  · exact Lift.B418.checked budget ht hf hs hh hd
  · exact Lift.B419.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=420) (by decide) (by decide) ht hf hh
  · exact Lift.B421.checked budget ht hf hs hh hd
  · exact Lift.B422.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=423) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=424) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=5) (b:=425) (by decide) (by decide) ht hf hh
  · exact Lift.B426.checked budget ht hf hs hh hd
  · exact Lift.B427.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=428) (by decide) (by decide) ht hf hh
  · exact Lift.B429.checked budget ht hf hs hh hd
  · exact Lift.B430.checked budget ht hf hs hh hd
  · exact Lift.B431.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=432) (by decide) (by decide) ht hf hh
  · exact Lift.B433.checked budget ht hf hs hh hd
  · exact Lift.B434.checked budget ht hf hs hh hd
  · exact Lift.B435.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=436) (by decide) (by decide) ht hf hh
  · exact Lift.B437.checked budget ht hf hs hh hd
  · exact Lift.B438.checked budget ht hf hs hh hd
  · exact Lift.B439.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=440) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=441) (by decide) (by decide) ht hf hh
  · exact Lift.B442.checked budget ht hf hs hh hd
  · exact Lift.B443.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=444) (by decide) (by decide) ht hf hh
  · exact Lift.B445.checked budget ht hf hs hh hd
  · exact Lift.B446.checked budget ht hf hs hh hd
  · exact Lift.B447.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=448) (by decide) (by decide) ht hf hh
  · exact Lift.B449.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=450) (by decide) (by decide) ht hf hh
  · exact Lift.B451.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=452) (by decide) (by decide) ht hf hh
  · exact Lift.B453.checked budget ht hf hs hh hd
  · exact Lift.B454.checked budget ht hf hs hh hd
  · exact Lift.B455.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=456) (by decide) (by decide) ht hf hh
  · exact Lift.B457.checked budget ht hf hs hh hd
  · exact Lift.B458.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=459) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=460) (by decide) (by decide) ht hf hh
  · exact Lift.B461.checked budget ht hf hs hh hd
  · exact Lift.B462.checked budget ht hf hs hh hd
  · exact Lift.B463.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=464) (by decide) (by decide) ht hf hh
  · exact Lift.B465.checked budget ht hf hs hh hd
  · exact Lift.B466.checked budget ht hf hs hh hd
  · exact Lift.B467.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=468) (by decide) (by decide) ht hf hh
  · exact Lift.B469.checked budget ht hf hs hh hd
  · exact Lift.B470.checked budget ht hf hs hh hd
  · exact Lift.B471.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=472) (by decide) (by decide) ht hf hh
  · exact Lift.B473.checked budget ht hf hs hh hd
  · exact Lift.B474.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=475) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=476) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=477) (by decide) (by decide) ht hf hh
  · exact Lift.B478.checked budget ht hf hs hh hd
  · exact Lift.B479.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=480) (by decide) (by decide) ht hf hh
  · exact Lift.B481.checked budget ht hf hs hh hd
  · exact Lift.B482.checked budget ht hf hs hh hd
  · exact Lift.B483.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=484) (by decide) (by decide) ht hf hh
  · exact Lift.B485.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=486) (by decide) (by decide) ht hf hh
  · exact Lift.B487.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=488) (by decide) (by decide) ht hf hh
  · exact Lift.B489.checked budget ht hf hs hh hd
  · exact squareFactor (p:=7) (b:=490) (by decide) (by decide) ht hf hh
  · exact Lift.B491.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=492) (by decide) (by decide) ht hf hh
  · exact Lift.B493.checked budget ht hf hs hh hd
  · exact Lift.B494.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=495) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=496) (by decide) (by decide) ht hf hh
  · exact Lift.B497.checked budget ht hf hs hh hd
  · exact Lift.B498.checked budget ht hf hs hh hd
  · exact Lift.B499.checked budget ht hf hs hh hd

end Erdos364.Finite
#print axioms Erdos364.Finite.block400
#check Erdos364.Finite.block400
