import JSP300.Partition
import JSP300.LiftRun64
import JSP300.SieveHeads64

namespace Erdos364.Finite
open Sieve.Approx.Band

theorem block64 (budget : Three.Budget) : Block 64 128 := by
  intro b hl hu n a ht hf hh
  obtain ⟨c,d,hs⟩ := decompose (by omega : 0 < n+1) ht.right
  rcases le_or_gt d (threshold b) with hd|hd
  · exact Heads64.checked hl hu hf.sf ht hf hs hh hd
  interval_cases b
  · exact squareFactor (p:=2) (b:=64) (by decide) (by decide) ht hf hh
  · exact Lift.B65.checked budget ht hf hs hh hd
  · exact Lift.B66.checked budget ht hf hs hh hd
  · exact Lift.B67.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=68) (by decide) (by decide) ht hf hh
  · exact Lift.B69.checked budget ht hf hs hh hd
  · exact Lift.B70.checked budget ht hf hs hh hd
  · exact Lift.B71.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=72) (by decide) (by decide) ht hf hh
  · exact Lift.B73.checked budget ht hf hs hh hd
  · exact Lift.B74.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=75) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=76) (by decide) (by decide) ht hf hh
  · exact Lift.B77.checked budget ht hf hs hh hd
  · exact Lift.B78.checked budget ht hf hs hh hd
  · exact Lift.B79.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=80) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=81) (by decide) (by decide) ht hf hh
  · exact Lift.B82.checked budget ht hf hs hh hd
  · exact Lift.B83.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=84) (by decide) (by decide) ht hf hh
  · exact Lift.B85.checked budget ht hf hs hh hd
  · exact Lift.B86.checked budget ht hf hs hh hd
  · exact Lift.B87.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=88) (by decide) (by decide) ht hf hh
  · exact Lift.B89.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=90) (by decide) (by decide) ht hf hh
  · exact Lift.B91.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=92) (by decide) (by decide) ht hf hh
  · exact Lift.B93.checked budget ht hf hs hh hd
  · exact Lift.B94.checked budget ht hf hs hh hd
  · exact Lift.B95.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=96) (by decide) (by decide) ht hf hh
  · exact Lift.B97.checked budget ht hf hs hh hd
  · exact squareFactor (p:=7) (b:=98) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=99) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=100) (by decide) (by decide) ht hf hh
  · exact Lift.B101.checked budget ht hf hs hh hd
  · exact Lift.B102.checked budget ht hf hs hh hd
  · exact Lift.B103.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=104) (by decide) (by decide) ht hf hh
  · exact Lift.B105.checked budget ht hf hs hh hd
  · exact Lift.B106.checked budget ht hf hs hh hd
  · exact Lift.B107.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=108) (by decide) (by decide) ht hf hh
  · exact Lift.B109.checked budget ht hf hs hh hd
  · exact Lift.B110.checked budget ht hf hs hh hd
  · exact Lift.B111.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=112) (by decide) (by decide) ht hf hh
  · exact Lift.B113.checked budget ht hf hs hh hd
  · exact Lift.B114.checked budget ht hf hs hh hd
  · exact Lift.B115.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=116) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=117) (by decide) (by decide) ht hf hh
  · exact Lift.B118.checked budget ht hf hs hh hd
  · exact Lift.B119.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=120) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=11) (b:=121) (by decide) (by decide) ht hf hh
  · exact Lift.B122.checked budget ht hf hs hh hd
  · exact Lift.B123.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=124) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=5) (b:=125) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=126) (by decide) (by decide) ht hf hh
  · exact Lift.B127.checked budget ht hf hs hh hd

end Erdos364.Finite
#print axioms Erdos364.Finite.block64
#check Erdos364.Finite.block64
