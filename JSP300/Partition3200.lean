import JSP300.Partition
import JSP300.LiftRun3200
import JSP300.SieveHeads3200

namespace Erdos364.Finite
open Sieve.Approx.Band

theorem block3200 (budget : Three.Budget) : Block 3200 3300 := by
  intro b hl hu n a ht hf hh
  obtain ⟨c,d,hs⟩ := decompose (by omega : 0 < n+1) ht.right
  rcases le_or_gt d (threshold b) with hd|hd
  · exact Heads3200.checked hl hu hf.sf ht hf hs hh hd
  interval_cases b
  · exact squareFactor (p:=2) (b:=3200) (by decide) (by decide) ht hf hh
  · exact Lift.B3201.checked budget ht hf hs hh hd
  · exact Lift.B3202.checked budget ht hf hs hh hd
  · exact Lift.B3203.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3204) (by decide) (by decide) ht hf hh
  · exact Lift.B3205.checked budget ht hf hs hh hd
  · exact Lift.B3206.checked budget ht hf hs hh hd
  · exact Lift.B3207.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3208) (by decide) (by decide) ht hf hh
  · exact Lift.B3209.checked budget ht hf hs hh hd
  · exact Lift.B3210.checked budget ht hf hs hh hd
  · exact squareFactor (p:=13) (b:=3211) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=3212) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=3213) (by decide) (by decide) ht hf hh
  · exact Lift.B3214.checked budget ht hf hs hh hd
  · exact Lift.B3215.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3216) (by decide) (by decide) ht hf hh
  · exact Lift.B3217.checked budget ht hf hs hh hd
  · exact Lift.B3218.checked budget ht hf hs hh hd
  · exact Lift.B3219.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3220) (by decide) (by decide) ht hf hh
  · exact Lift.B3221.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=3222) (by decide) (by decide) ht hf hh
  · exact Lift.B3223.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3224) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=5) (b:=3225) (by decide) (by decide) ht hf hh
  · exact Lift.B3226.checked budget ht hf hs hh hd
  · exact Lift.B3227.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3228) (by decide) (by decide) ht hf hh
  · exact Lift.B3229.checked budget ht hf hs hh hd
  · exact Lift.B3230.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=3231) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=3232) (by decide) (by decide) ht hf hh
  · exact Lift.B3233.checked budget ht hf hs hh hd
  · exact squareFactor (p:=7) (b:=3234) (by decide) (by decide) ht hf hh
  · exact Lift.B3235.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3236) (by decide) (by decide) ht hf hh
  · exact Lift.B3237.checked budget ht hf hs hh hd
  · exact Lift.B3238.checked budget ht hf hs hh hd
  · exact Lift.B3239.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3240) (by decide) (by decide) ht hf hh
  · exact Lift.B3241.checked budget ht hf hs hh hd
  · exact Lift.B3242.checked budget ht hf hs hh hd
  · exact Lift.B3243.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3244) (by decide) (by decide) ht hf hh
  · exact Lift.B3245.checked budget ht hf hs hh hd
  · exact Lift.B3246.checked budget ht hf hs hh hd
  · exact Lift.B3247.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3248) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=3249) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=5) (b:=3250) (by decide) (by decide) ht hf hh
  · exact Lift.B3251.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3252) (by decide) (by decide) ht hf hh
  · exact Lift.B3253.checked budget ht hf hs hh hd
  · exact Lift.B3254.checked budget ht hf hs hh hd
  · exact Lift.B3255.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3256) (by decide) (by decide) ht hf hh
  · exact Lift.B3257.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=3258) (by decide) (by decide) ht hf hh
  · exact Lift.B3259.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3260) (by decide) (by decide) ht hf hh
  · exact Lift.B3261.checked budget ht hf hs hh hd
  · exact Lift.B3262.checked budget ht hf hs hh hd
  · exact Lift.B3263.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3264) (by decide) (by decide) ht hf hh
  · exact Lift.B3265.checked budget ht hf hs hh hd
  · exact Lift.B3266.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=3267) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=3268) (by decide) (by decide) ht hf hh
  · exact Lift.B3269.checked budget ht hf hs hh hd
  · exact Lift.B3270.checked budget ht hf hs hh hd
  · exact Lift.B3271.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3272) (by decide) (by decide) ht hf hh
  · exact Lift.B3273.checked budget ht hf hs hh hd
  · exact Lift.B3274.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=3275) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=3276) (by decide) (by decide) ht hf hh
  · exact Lift.B3277.checked budget ht hf hs hh hd
  · exact Lift.B3278.checked budget ht hf hs hh hd
  · exact Lift.B3279.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3280) (by decide) (by decide) ht hf hh
  · exact Lift.B3281.checked budget ht hf hs hh hd
  · exact Lift.B3282.checked budget ht hf hs hh hd
  · exact squareFactor (p:=7) (b:=3283) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=3284) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=3285) (by decide) (by decide) ht hf hh
  · exact Lift.B3286.checked budget ht hf hs hh hd
  · exact Lift.B3287.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3288) (by decide) (by decide) ht hf hh
  · exact Lift.B3289.checked budget ht hf hs hh hd
  · exact Lift.B3290.checked budget ht hf hs hh hd
  · exact Lift.B3291.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3292) (by decide) (by decide) ht hf hh
  · exact Lift.B3293.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=3294) (by decide) (by decide) ht hf hh
  · exact Lift.B3295.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3296) (by decide) (by decide) ht hf hh
  · exact Lift.B3297.checked budget ht hf hs hh hd
  · exact Lift.B3298.checked budget ht hf hs hh hd
  · exact Lift.B3299.checked budget ht hf hs hh hd

end Erdos364.Finite
#print axioms Erdos364.Finite.block3200
#check Erdos364.Finite.block3200
