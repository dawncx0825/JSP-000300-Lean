import JSP300.Partition
import JSP300.LiftRun700
import JSP300.SieveHeads700

namespace Erdos364.Finite
open Sieve.Approx.Band

theorem block700 (budget : Three.Budget) : Block 700 800 := by
  intro b hl hu n a ht hf hh
  obtain ⟨c,d,hs⟩ := decompose (by omega : 0 < n+1) ht.right
  rcases le_or_gt d (threshold b) with hd|hd
  · exact Heads700.checked hl hu hf.sf ht hf hs hh hd
  interval_cases b
  · exact squareFactor (p:=2) (b:=700) (by decide) (by decide) ht hf hh
  · exact Lift.B701.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=702) (by decide) (by decide) ht hf hh
  · exact Lift.B703.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=704) (by decide) (by decide) ht hf hh
  · exact Lift.B705.checked budget ht hf hs hh hd
  · exact Lift.B706.checked budget ht hf hs hh hd
  · exact Lift.B707.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=708) (by decide) (by decide) ht hf hh
  · exact Lift.B709.checked budget ht hf hs hh hd
  · exact Lift.B710.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=711) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=712) (by decide) (by decide) ht hf hh
  · exact Lift.B713.checked budget ht hf hs hh hd
  · exact Lift.B714.checked budget ht hf hs hh hd
  · exact Lift.B715.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=716) (by decide) (by decide) ht hf hh
  · exact Lift.B717.checked budget ht hf hs hh hd
  · exact Lift.B718.checked budget ht hf hs hh hd
  · exact Lift.B719.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=720) (by decide) (by decide) ht hf hh
  · exact Lift.B721.checked budget ht hf hs hh hd
  · exact squareFactor (p:=19) (b:=722) (by decide) (by decide) ht hf hh
  · exact Lift.B723.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=724) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=5) (b:=725) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=11) (b:=726) (by decide) (by decide) ht hf hh
  · exact Lift.B727.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=728) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=729) (by decide) (by decide) ht hf hh
  · exact Lift.B730.checked budget ht hf hs hh hd
  · exact Lift.B731.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=732) (by decide) (by decide) ht hf hh
  · exact Lift.B733.checked budget ht hf hs hh hd
  · exact Lift.B734.checked budget ht hf hs hh hd
  · exact squareFactor (p:=7) (b:=735) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=736) (by decide) (by decide) ht hf hh
  · exact Lift.B737.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=738) (by decide) (by decide) ht hf hh
  · exact Lift.B739.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=740) (by decide) (by decide) ht hf hh
  · exact Lift.B741.checked budget ht hf hs hh hd
  · exact Lift.B742.checked budget ht hf hs hh hd
  · exact Lift.B743.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=744) (by decide) (by decide) ht hf hh
  · exact Lift.B745.checked budget ht hf hs hh hd
  · exact Lift.B746.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=747) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=748) (by decide) (by decide) ht hf hh
  · exact Lift.B749.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=750) (by decide) (by decide) ht hf hh
  · exact Lift.B751.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=752) (by decide) (by decide) ht hf hh
  · exact Lift.B753.checked budget ht hf hs hh hd
  · exact Lift.B754.checked budget ht hf hs hh hd
  · exact Lift.B755.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=756) (by decide) (by decide) ht hf hh
  · exact Lift.B757.checked budget ht hf hs hh hd
  · exact Lift.B758.checked budget ht hf hs hh hd
  · exact Lift.B759.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=760) (by decide) (by decide) ht hf hh
  · exact Lift.B761.checked budget ht hf hs hh hd
  · exact Lift.B762.checked budget ht hf hs hh hd
  · exact Lift.B763.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=764) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=765) (by decide) (by decide) ht hf hh
  · exact Lift.B766.checked budget ht hf hs hh hd
  · exact Lift.B767.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=768) (by decide) (by decide) ht hf hh
  · exact Lift.B769.checked budget ht hf hs hh hd
  · exact Lift.B770.checked budget ht hf hs hh hd
  · exact Lift.B771.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=772) (by decide) (by decide) ht hf hh
  · exact Lift.B773.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=774) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=5) (b:=775) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=776) (by decide) (by decide) ht hf hh
  · exact Lift.B777.checked budget ht hf hs hh hd
  · exact Lift.B778.checked budget ht hf hs hh hd
  · exact Lift.B779.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=780) (by decide) (by decide) ht hf hh
  · exact Lift.B781.checked budget ht hf hs hh hd
  · exact Lift.B782.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=783) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=784) (by decide) (by decide) ht hf hh
  · exact Lift.B785.checked budget ht hf hs hh hd
  · exact Lift.B786.checked budget ht hf hs hh hd
  · exact Lift.B787.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=788) (by decide) (by decide) ht hf hh
  · exact Lift.B789.checked budget ht hf hs hh hd
  · exact Lift.B790.checked budget ht hf hs hh hd
  · exact Lift.B791.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=792) (by decide) (by decide) ht hf hh
  · exact Lift.B793.checked budget ht hf hs hh hd
  · exact Lift.B794.checked budget ht hf hs hh hd
  · exact Lift.B795.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=796) (by decide) (by decide) ht hf hh
  · exact Lift.B797.checked budget ht hf hs hh hd
  · exact Lift.B798.checked budget ht hf hs hh hd
  · exact Lift.B799.checked budget ht hf hs hh hd

end Erdos364.Finite
#print axioms Erdos364.Finite.block700
#check Erdos364.Finite.block700
