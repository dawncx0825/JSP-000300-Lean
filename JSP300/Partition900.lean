import JSP300.Partition
import JSP300.LiftRun900
import JSP300.SieveHeads900

namespace Erdos364.Finite
open Sieve.Approx.Band

theorem block900 (budget : Three.Budget) : Block 900 1000 := by
  intro b hl hu n a ht hf hh
  obtain ⟨c,d,hs⟩ := decompose (by omega : 0 < n+1) ht.right
  rcases le_or_gt d (threshold b) with hd|hd
  · exact Heads900.checked hl hu hf.sf ht hf hs hh hd
  interval_cases b
  · exact squareFactor (p:=2) (b:=900) (by decide) (by decide) ht hf hh
  · exact Lift.B901.checked budget ht hf hs hh hd
  · exact Lift.B902.checked budget ht hf hs hh hd
  · exact Lift.B903.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=904) (by decide) (by decide) ht hf hh
  · exact Lift.B905.checked budget ht hf hs hh hd
  · exact Lift.B906.checked budget ht hf hs hh hd
  · exact Lift.B907.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=908) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=909) (by decide) (by decide) ht hf hh
  · exact Lift.B910.checked budget ht hf hs hh hd
  · exact Lift.B911.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=912) (by decide) (by decide) ht hf hh
  · exact Lift.B913.checked budget ht hf hs hh hd
  · exact Lift.B914.checked budget ht hf hs hh hd
  · exact Lift.B915.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=916) (by decide) (by decide) ht hf hh
  · exact Lift.B917.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=918) (by decide) (by decide) ht hf hh
  · exact Lift.B919.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=920) (by decide) (by decide) ht hf hh
  · exact Lift.B921.checked budget ht hf hs hh hd
  · exact Lift.B922.checked budget ht hf hs hh hd
  · exact Lift.B923.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=924) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=5) (b:=925) (by decide) (by decide) ht hf hh
  · exact Lift.B926.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=927) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=928) (by decide) (by decide) ht hf hh
  · exact Lift.B929.checked budget ht hf hs hh hd
  · exact Lift.B930.checked budget ht hf hs hh hd
  · exact squareFactor (p:=7) (b:=931) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=932) (by decide) (by decide) ht hf hh
  · exact Lift.B933.checked budget ht hf hs hh hd
  · exact Lift.B934.checked budget ht hf hs hh hd
  · exact Lift.B935.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=936) (by decide) (by decide) ht hf hh
  · exact Lift.B937.checked budget ht hf hs hh hd
  · exact Lift.B938.checked budget ht hf hs hh hd
  · exact Lift.B939.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=940) (by decide) (by decide) ht hf hh
  · exact Lift.B941.checked budget ht hf hs hh hd
  · exact Lift.B942.checked budget ht hf hs hh hd
  · exact Lift.B943.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=944) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=945) (by decide) (by decide) ht hf hh
  · exact Lift.B946.checked budget ht hf hs hh hd
  · exact Lift.B947.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=948) (by decide) (by decide) ht hf hh
  · exact Lift.B949.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=950) (by decide) (by decide) ht hf hh
  · exact Lift.B951.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=952) (by decide) (by decide) ht hf hh
  · exact Lift.B953.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=954) (by decide) (by decide) ht hf hh
  · exact Lift.B955.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=956) (by decide) (by decide) ht hf hh
  · exact Lift.B957.checked budget ht hf hs hh hd
  · exact Lift.B958.checked budget ht hf hs hh hd
  · exact Lift.B959.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=960) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=31) (b:=961) (by decide) (by decide) ht hf hh
  · exact Lift.B962.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=963) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=964) (by decide) (by decide) ht hf hh
  · exact Lift.B965.checked budget ht hf hs hh hd
  · exact Lift.B966.checked budget ht hf hs hh hd
  · exact Lift.B967.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=968) (by decide) (by decide) ht hf hh
  · exact Lift.B969.checked budget ht hf hs hh hd
  · exact Lift.B970.checked budget ht hf hs hh hd
  · exact Lift.B971.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=972) (by decide) (by decide) ht hf hh
  · exact Lift.B973.checked budget ht hf hs hh hd
  · exact Lift.B974.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=975) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=976) (by decide) (by decide) ht hf hh
  · exact Lift.B977.checked budget ht hf hs hh hd
  · exact Lift.B978.checked budget ht hf hs hh hd
  · exact Lift.B979.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=980) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=981) (by decide) (by decide) ht hf hh
  · exact Lift.B982.checked budget ht hf hs hh hd
  · exact Lift.B983.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=984) (by decide) (by decide) ht hf hh
  · exact Lift.B985.checked budget ht hf hs hh hd
  · exact Lift.B986.checked budget ht hf hs hh hd
  · exact Lift.B987.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=988) (by decide) (by decide) ht hf hh
  · exact Lift.B989.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=990) (by decide) (by decide) ht hf hh
  · exact Lift.B991.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=992) (by decide) (by decide) ht hf hh
  · exact Lift.B993.checked budget ht hf hs hh hd
  · exact Lift.B994.checked budget ht hf hs hh hd
  · exact Lift.B995.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=996) (by decide) (by decide) ht hf hh
  · exact Lift.B997.checked budget ht hf hs hh hd
  · exact Lift.B998.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=999) (by decide) (by decide) ht hf hh

end Erdos364.Finite
#print axioms Erdos364.Finite.block900
#check Erdos364.Finite.block900
