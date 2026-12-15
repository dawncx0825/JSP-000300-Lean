import JSP300.Partition
import JSP300.LiftRun600
import JSP300.SieveHeads600

namespace Erdos364.Finite
open Sieve.Approx.Band

theorem block600 (budget : Three.Budget) : Block 600 700 := by
  intro b hl hu n a ht hf hh
  obtain ⟨c,d,hs⟩ := decompose (by omega : 0 < n+1) ht.right
  rcases le_or_gt d (threshold b) with hd|hd
  · exact Heads600.checked hl hu hf.sf ht hf hs hh hd
  interval_cases b
  · exact squareFactor (p:=2) (b:=600) (by decide) (by decide) ht hf hh
  · exact Lift.B601.checked budget ht hf hs hh hd
  · exact Lift.B602.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=603) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=604) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=11) (b:=605) (by decide) (by decide) ht hf hh
  · exact Lift.B606.checked budget ht hf hs hh hd
  · exact Lift.B607.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=608) (by decide) (by decide) ht hf hh
  · exact Lift.B609.checked budget ht hf hs hh hd
  · exact Lift.B610.checked budget ht hf hs hh hd
  · exact Lift.B611.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=612) (by decide) (by decide) ht hf hh
  · exact Lift.B613.checked budget ht hf hs hh hd
  · exact Lift.B614.checked budget ht hf hs hh hd
  · exact Lift.B615.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=616) (by decide) (by decide) ht hf hh
  · exact Lift.B617.checked budget ht hf hs hh hd
  · exact Lift.B618.checked budget ht hf hs hh hd
  · exact Lift.B619.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=620) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=621) (by decide) (by decide) ht hf hh
  · exact Lift.B622.checked budget ht hf hs hh hd
  · exact Lift.B623.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=624) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=5) (b:=625) (by decide) (by decide) ht hf hh
  · exact Lift.B626.checked budget ht hf hs hh hd
  · exact Lift.B627.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=628) (by decide) (by decide) ht hf hh
  · exact Lift.B629.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=630) (by decide) (by decide) ht hf hh
  · exact Lift.B631.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=632) (by decide) (by decide) ht hf hh
  · exact Lift.B633.checked budget ht hf hs hh hd
  · exact Lift.B634.checked budget ht hf hs hh hd
  · exact Lift.B635.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=636) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=7) (b:=637) (by decide) (by decide) ht hf hh
  · exact Lift.B638.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=639) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=640) (by decide) (by decide) ht hf hh
  · exact Lift.B641.checked budget ht hf hs hh hd
  · exact Lift.B642.checked budget ht hf hs hh hd
  · exact Lift.B643.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=644) (by decide) (by decide) ht hf hh
  · exact Lift.B645.checked budget ht hf hs hh hd
  · exact Lift.B646.checked budget ht hf hs hh hd
  · exact Lift.B647.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=648) (by decide) (by decide) ht hf hh
  · exact Lift.B649.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=650) (by decide) (by decide) ht hf hh
  · exact Lift.B651.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=652) (by decide) (by decide) ht hf hh
  · exact Lift.B653.checked budget ht hf hs hh hd
  · exact Lift.B654.checked budget ht hf hs hh hd
  · exact Lift.B655.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=656) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=657) (by decide) (by decide) ht hf hh
  · exact Lift.B658.checked budget ht hf hs hh hd
  · exact Lift.B659.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=660) (by decide) (by decide) ht hf hh
  · exact Lift.B661.checked budget ht hf hs hh hd
  · exact Lift.B662.checked budget ht hf hs hh hd
  · exact Lift.B663.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=664) (by decide) (by decide) ht hf hh
  · exact Lift.B665.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=666) (by decide) (by decide) ht hf hh
  · exact Lift.B667.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=668) (by decide) (by decide) ht hf hh
  · exact Lift.B669.checked budget ht hf hs hh hd
  · exact Lift.B670.checked budget ht hf hs hh hd
  · exact Lift.B671.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=672) (by decide) (by decide) ht hf hh
  · exact Lift.B673.checked budget ht hf hs hh hd
  · exact Lift.B674.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=675) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=676) (by decide) (by decide) ht hf hh
  · exact Lift.B677.checked budget ht hf hs hh hd
  · exact Lift.B678.checked budget ht hf hs hh hd
  · exact Lift.B679.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=680) (by decide) (by decide) ht hf hh
  · exact Lift.B681.checked budget ht hf hs hh hd
  · exact Lift.B682.checked budget ht hf hs hh hd
  · exact Lift.B683.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=684) (by decide) (by decide) ht hf hh
  · exact Lift.B685.checked budget ht hf hs hh hd
  · exact squareFactor (p:=7) (b:=686) (by decide) (by decide) ht hf hh
  · exact Lift.B687.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=688) (by decide) (by decide) ht hf hh
  · exact Lift.B689.checked budget ht hf hs hh hd
  · exact Lift.B690.checked budget ht hf hs hh hd
  · exact Lift.B691.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=692) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=693) (by decide) (by decide) ht hf hh
  · exact Lift.B694.checked budget ht hf hs hh hd
  · exact Lift.B695.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=696) (by decide) (by decide) ht hf hh
  · exact Lift.B697.checked budget ht hf hs hh hd
  · exact Lift.B698.checked budget ht hf hs hh hd
  · exact Lift.B699.checked budget ht hf hs hh hd

end Erdos364.Finite
#print axioms Erdos364.Finite.block600
#check Erdos364.Finite.block600
