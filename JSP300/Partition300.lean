import JSP300.Partition
import JSP300.LiftRun300
import JSP300.SieveHeads300

namespace Erdos364.Finite
open Sieve.Approx.Band

theorem block300 (budget : Three.Budget) : Block 300 400 := by
  intro b hl hu n a ht hf hh
  obtain ⟨c,d,hs⟩ := decompose (by omega : 0 < n+1) ht.right
  rcases le_or_gt d (threshold b) with hd|hd
  · exact Heads300.checked hl hu hf.sf ht hf hs hh hd
  interval_cases b
  · exact squareFactor (p:=2) (b:=300) (by decide) (by decide) ht hf hh
  · exact Lift.B301.checked budget ht hf hs hh hd
  · exact Lift.B302.checked budget ht hf hs hh hd
  · exact Lift.B303.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=304) (by decide) (by decide) ht hf hh
  · exact Lift.B305.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=306) (by decide) (by decide) ht hf hh
  · exact Lift.B307.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=308) (by decide) (by decide) ht hf hh
  · exact Lift.B309.checked budget ht hf hs hh hd
  · exact Lift.B310.checked budget ht hf hs hh hd
  · exact Lift.B311.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=312) (by decide) (by decide) ht hf hh
  · exact Lift.B313.checked budget ht hf hs hh hd
  · exact Lift.B314.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=315) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=316) (by decide) (by decide) ht hf hh
  · exact Lift.B317.checked budget ht hf hs hh hd
  · exact Lift.B318.checked budget ht hf hs hh hd
  · exact Lift.B319.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=320) (by decide) (by decide) ht hf hh
  · exact Lift.B321.checked budget ht hf hs hh hd
  · exact Lift.B322.checked budget ht hf hs hh hd
  · exact Lift.B323.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=324) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=5) (b:=325) (by decide) (by decide) ht hf hh
  · exact Lift.B326.checked budget ht hf hs hh hd
  · exact Lift.B327.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=328) (by decide) (by decide) ht hf hh
  · exact Lift.B329.checked budget ht hf hs hh hd
  · exact Lift.B330.checked budget ht hf hs hh hd
  · exact Lift.B331.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=332) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=333) (by decide) (by decide) ht hf hh
  · exact Lift.B334.checked budget ht hf hs hh hd
  · exact Lift.B335.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=336) (by decide) (by decide) ht hf hh
  · exact Lift.B337.checked budget ht hf hs hh hd
  · exact squareFactor (p:=13) (b:=338) (by decide) (by decide) ht hf hh
  · exact Lift.B339.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=340) (by decide) (by decide) ht hf hh
  · exact Lift.B341.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=342) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=7) (b:=343) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=344) (by decide) (by decide) ht hf hh
  · exact Lift.B345.checked budget ht hf hs hh hd
  · exact Lift.B346.checked budget ht hf hs hh hd
  · exact Lift.B347.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=348) (by decide) (by decide) ht hf hh
  · exact Lift.B349.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=350) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=351) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=352) (by decide) (by decide) ht hf hh
  · exact Lift.B353.checked budget ht hf hs hh hd
  · exact Lift.B354.checked budget ht hf hs hh hd
  · exact Lift.B355.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=356) (by decide) (by decide) ht hf hh
  · exact Lift.B357.checked budget ht hf hs hh hd
  · exact Lift.B358.checked budget ht hf hs hh hd
  · exact Lift.B359.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=360) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=19) (b:=361) (by decide) (by decide) ht hf hh
  · exact Lift.B362.checked budget ht hf hs hh hd
  · exact squareFactor (p:=11) (b:=363) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=364) (by decide) (by decide) ht hf hh
  · exact Lift.B365.checked budget ht hf hs hh hd
  · exact Lift.B366.checked budget ht hf hs hh hd
  · exact Lift.B367.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=368) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=369) (by decide) (by decide) ht hf hh
  · exact Lift.B370.checked budget ht hf hs hh hd
  · exact Lift.B371.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=372) (by decide) (by decide) ht hf hh
  · exact Lift.B373.checked budget ht hf hs hh hd
  · exact Lift.B374.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=375) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=376) (by decide) (by decide) ht hf hh
  · exact Lift.B377.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=378) (by decide) (by decide) ht hf hh
  · exact Lift.B379.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=380) (by decide) (by decide) ht hf hh
  · exact Lift.B381.checked budget ht hf hs hh hd
  · exact Lift.B382.checked budget ht hf hs hh hd
  · exact Lift.B383.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=384) (by decide) (by decide) ht hf hh
  · exact Lift.B385.checked budget ht hf hs hh hd
  · exact Lift.B386.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=387) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=388) (by decide) (by decide) ht hf hh
  · exact Lift.B389.checked budget ht hf hs hh hd
  · exact Lift.B390.checked budget ht hf hs hh hd
  · exact Lift.B391.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=392) (by decide) (by decide) ht hf hh
  · exact Lift.B393.checked budget ht hf hs hh hd
  · exact Lift.B394.checked budget ht hf hs hh hd
  · exact Lift.B395.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=396) (by decide) (by decide) ht hf hh
  · exact Lift.B397.checked budget ht hf hs hh hd
  · exact Lift.B398.checked budget ht hf hs hh hd
  · exact Lift.B399.checked budget ht hf hs hh hd

end Erdos364.Finite
#print axioms Erdos364.Finite.block300
#check Erdos364.Finite.block300
