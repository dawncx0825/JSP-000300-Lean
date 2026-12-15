import JSP300.Partition
import JSP300.LiftRun800
import JSP300.SieveHeads800

namespace Erdos364.Finite
open Sieve.Approx.Band

theorem block800 (budget : Three.Budget) : Block 800 900 := by
  intro b hl hu n a ht hf hh
  obtain ⟨c,d,hs⟩ := decompose (by omega : 0 < n+1) ht.right
  rcases le_or_gt d (threshold b) with hd|hd
  · exact Heads800.checked hl hu hf.sf ht hf hs hh hd
  interval_cases b
  · exact squareFactor (p:=2) (b:=800) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=801) (by decide) (by decide) ht hf hh
  · exact Lift.B802.checked budget ht hf hs hh hd
  · exact Lift.B803.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=804) (by decide) (by decide) ht hf hh
  · exact Lift.B805.checked budget ht hf hs hh hd
  · exact Lift.B806.checked budget ht hf hs hh hd
  · exact Lift.B807.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=808) (by decide) (by decide) ht hf hh
  · exact Lift.B809.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=810) (by decide) (by decide) ht hf hh
  · exact Lift.B811.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=812) (by decide) (by decide) ht hf hh
  · exact Lift.B813.checked budget ht hf hs hh hd
  · exact Lift.B814.checked budget ht hf hs hh hd
  · exact Lift.B815.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=816) (by decide) (by decide) ht hf hh
  · exact Lift.B817.checked budget ht hf hs hh hd
  · exact Lift.B818.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=819) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=820) (by decide) (by decide) ht hf hh
  · exact Lift.B821.checked budget ht hf hs hh hd
  · exact Lift.B822.checked budget ht hf hs hh hd
  · exact Lift.B823.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=824) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=5) (b:=825) (by decide) (by decide) ht hf hh
  · exact Lift.B826.checked budget ht hf hs hh hd
  · exact Lift.B827.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=828) (by decide) (by decide) ht hf hh
  · exact Lift.B829.checked budget ht hf hs hh hd
  · exact Lift.B830.checked budget ht hf hs hh hd
  · exact Lift.B831.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=832) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=7) (b:=833) (by decide) (by decide) ht hf hh
  · exact Lift.B834.checked budget ht hf hs hh hd
  · exact Lift.B835.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=836) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=837) (by decide) (by decide) ht hf hh
  · exact Lift.B838.checked budget ht hf hs hh hd
  · exact Lift.B839.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=840) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=29) (b:=841) (by decide) (by decide) ht hf hh
  · exact Lift.B842.checked budget ht hf hs hh hd
  · exact Lift.B843.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=844) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=13) (b:=845) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=846) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=11) (b:=847) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=848) (by decide) (by decide) ht hf hh
  · exact Lift.B849.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=850) (by decide) (by decide) ht hf hh
  · exact Lift.B851.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=852) (by decide) (by decide) ht hf hh
  · exact Lift.B853.checked budget ht hf hs hh hd
  · exact Lift.B854.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=855) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=856) (by decide) (by decide) ht hf hh
  · exact Lift.B857.checked budget ht hf hs hh hd
  · exact Lift.B858.checked budget ht hf hs hh hd
  · exact Lift.B859.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=860) (by decide) (by decide) ht hf hh
  · exact Lift.B861.checked budget ht hf hs hh hd
  · exact Lift.B862.checked budget ht hf hs hh hd
  · exact Lift.B863.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=864) (by decide) (by decide) ht hf hh
  · exact Lift.B865.checked budget ht hf hs hh hd
  · exact Lift.B866.checked budget ht hf hs hh hd
  · exact squareFactor (p:=17) (b:=867) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=868) (by decide) (by decide) ht hf hh
  · exact Lift.B869.checked budget ht hf hs hh hd
  · exact Lift.B870.checked budget ht hf hs hh hd
  · exact Lift.B871.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=872) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=873) (by decide) (by decide) ht hf hh
  · exact Lift.B874.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=875) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=876) (by decide) (by decide) ht hf hh
  · exact Lift.B877.checked budget ht hf hs hh hd
  · exact Lift.B878.checked budget ht hf hs hh hd
  · exact Lift.B879.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=880) (by decide) (by decide) ht hf hh
  · exact Lift.B881.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=882) (by decide) (by decide) ht hf hh
  · exact Lift.B883.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=884) (by decide) (by decide) ht hf hh
  · exact Lift.B885.checked budget ht hf hs hh hd
  · exact Lift.B886.checked budget ht hf hs hh hd
  · exact Lift.B887.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=888) (by decide) (by decide) ht hf hh
  · exact Lift.B889.checked budget ht hf hs hh hd
  · exact Lift.B890.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=891) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=892) (by decide) (by decide) ht hf hh
  · exact Lift.B893.checked budget ht hf hs hh hd
  · exact Lift.B894.checked budget ht hf hs hh hd
  · exact Lift.B895.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=896) (by decide) (by decide) ht hf hh
  · exact Lift.B897.checked budget ht hf hs hh hd
  · exact Lift.B898.checked budget ht hf hs hh hd
  · exact Lift.B899.checked budget ht hf hs hh hd

end Erdos364.Finite
#print axioms Erdos364.Finite.block800
#check Erdos364.Finite.block800
