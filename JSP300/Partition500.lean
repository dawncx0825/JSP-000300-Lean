import JSP300.Partition
import JSP300.LiftRun500
import JSP300.SieveHeads500

namespace Erdos364.Finite
open Sieve.Approx.Band

theorem block500 (budget : Three.Budget) : Block 500 600 := by
  intro b hl hu n a ht hf hh
  obtain ⟨c,d,hs⟩ := decompose (by omega : 0 < n+1) ht.right
  rcases le_or_gt d (threshold b) with hd|hd
  · exact Heads500.checked hl hu hf.sf ht hf hs hh hd
  interval_cases b
  · exact squareFactor (p:=2) (b:=500) (by decide) (by decide) ht hf hh
  · exact Lift.B501.checked budget ht hf hs hh hd
  · exact Lift.B502.checked budget ht hf hs hh hd
  · exact Lift.B503.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=504) (by decide) (by decide) ht hf hh
  · exact Lift.B505.checked budget ht hf hs hh hd
  · exact Lift.B506.checked budget ht hf hs hh hd
  · exact squareFactor (p:=13) (b:=507) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=508) (by decide) (by decide) ht hf hh
  · exact Lift.B509.checked budget ht hf hs hh hd
  · exact Lift.B510.checked budget ht hf hs hh hd
  · exact Lift.B511.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=512) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=513) (by decide) (by decide) ht hf hh
  · exact Lift.B514.checked budget ht hf hs hh hd
  · exact Lift.B515.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=516) (by decide) (by decide) ht hf hh
  · exact Lift.B517.checked budget ht hf hs hh hd
  · exact Lift.B518.checked budget ht hf hs hh hd
  · exact Lift.B519.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=520) (by decide) (by decide) ht hf hh
  · exact Lift.B521.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=522) (by decide) (by decide) ht hf hh
  · exact Lift.B523.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=524) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=5) (b:=525) (by decide) (by decide) ht hf hh
  · exact Lift.B526.checked budget ht hf hs hh hd
  · exact Lift.B527.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=528) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=23) (b:=529) (by decide) (by decide) ht hf hh
  · exact Lift.B530.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=531) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=532) (by decide) (by decide) ht hf hh
  · exact Lift.B533.checked budget ht hf hs hh hd
  · exact Lift.B534.checked budget ht hf hs hh hd
  · exact Lift.B535.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=536) (by decide) (by decide) ht hf hh
  · exact Lift.B537.checked budget ht hf hs hh hd
  · exact Lift.B538.checked budget ht hf hs hh hd
  · exact squareFactor (p:=7) (b:=539) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=540) (by decide) (by decide) ht hf hh
  · exact Lift.B541.checked budget ht hf hs hh hd
  · exact Lift.B542.checked budget ht hf hs hh hd
  · exact Lift.B543.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=544) (by decide) (by decide) ht hf hh
  · exact Lift.B545.checked budget ht hf hs hh hd
  · exact Lift.B546.checked budget ht hf hs hh hd
  · exact Lift.B547.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=548) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=549) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=5) (b:=550) (by decide) (by decide) ht hf hh
  · exact Lift.B551.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=552) (by decide) (by decide) ht hf hh
  · exact Lift.B553.checked budget ht hf hs hh hd
  · exact Lift.B554.checked budget ht hf hs hh hd
  · exact Lift.B555.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=556) (by decide) (by decide) ht hf hh
  · exact Lift.B557.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=558) (by decide) (by decide) ht hf hh
  · exact Lift.B559.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=560) (by decide) (by decide) ht hf hh
  · exact Lift.B561.checked budget ht hf hs hh hd
  · exact Lift.B562.checked budget ht hf hs hh hd
  · exact Lift.B563.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=564) (by decide) (by decide) ht hf hh
  · exact Lift.B565.checked budget ht hf hs hh hd
  · exact Lift.B566.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=567) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=568) (by decide) (by decide) ht hf hh
  · exact Lift.B569.checked budget ht hf hs hh hd
  · exact Lift.B570.checked budget ht hf hs hh hd
  · exact Lift.B571.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=572) (by decide) (by decide) ht hf hh
  · exact Lift.B573.checked budget ht hf hs hh hd
  · exact Lift.B574.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=575) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=576) (by decide) (by decide) ht hf hh
  · exact Lift.B577.checked budget ht hf hs hh hd
  · exact squareFactor (p:=17) (b:=578) (by decide) (by decide) ht hf hh
  · exact Lift.B579.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=580) (by decide) (by decide) ht hf hh
  · exact Lift.B581.checked budget ht hf hs hh hd
  · exact Lift.B582.checked budget ht hf hs hh hd
  · exact Lift.B583.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=584) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=585) (by decide) (by decide) ht hf hh
  · exact Lift.B586.checked budget ht hf hs hh hd
  · exact Lift.B587.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=588) (by decide) (by decide) ht hf hh
  · exact Lift.B589.checked budget ht hf hs hh hd
  · exact Lift.B590.checked budget ht hf hs hh hd
  · exact Lift.B591.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=592) (by decide) (by decide) ht hf hh
  · exact Lift.B593.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=594) (by decide) (by decide) ht hf hh
  · exact Lift.B595.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=596) (by decide) (by decide) ht hf hh
  · exact Lift.B597.checked budget ht hf hs hh hd
  · exact Lift.B598.checked budget ht hf hs hh hd
  · exact Lift.B599.checked budget ht hf hs hh hd

end Erdos364.Finite
#print axioms Erdos364.Finite.block500
#check Erdos364.Finite.block500
