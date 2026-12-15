import JSP300.Partition
import JSP300.LiftRun3300
import JSP300.SieveHeads3300

namespace Erdos364.Finite
open Sieve.Approx.Band

theorem block3300 (budget : Three.Budget) : Block 3300 3400 := by
  intro b hl hu n a ht hf hh
  obtain ⟨c,d,hs⟩ := decompose (by omega : 0 < n+1) ht.right
  rcases le_or_gt d (threshold b) with hd|hd
  · exact Heads3300.checked hl hu hf.sf ht hf hs hh hd
  interval_cases b
  · exact squareFactor (p:=2) (b:=3300) (by decide) (by decide) ht hf hh
  · exact Lift.B3301.checked budget ht hf hs hh hd
  · exact Lift.B3302.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=3303) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=3304) (by decide) (by decide) ht hf hh
  · exact Lift.B3305.checked budget ht hf hs hh hd
  · exact Lift.B3306.checked budget ht hf hs hh hd
  · exact Lift.B3307.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3308) (by decide) (by decide) ht hf hh
  · exact Lift.B3309.checked budget ht hf hs hh hd
  · exact Lift.B3310.checked budget ht hf hs hh hd
  · exact Lift.B3311.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3312) (by decide) (by decide) ht hf hh
  · exact Lift.B3313.checked budget ht hf hs hh hd
  · exact Lift.B3314.checked budget ht hf hs hh hd
  · exact Lift.B3315.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3316) (by decide) (by decide) ht hf hh
  · exact Lift.B3317.checked budget ht hf hs hh hd
  · exact Lift.B3318.checked budget ht hf hs hh hd
  · exact Lift.B3319.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3320) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=3321) (by decide) (by decide) ht hf hh
  · exact Lift.B3322.checked budget ht hf hs hh hd
  · exact Lift.B3323.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3324) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=5) (b:=3325) (by decide) (by decide) ht hf hh
  · exact Lift.B3326.checked budget ht hf hs hh hd
  · exact Lift.B3327.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3328) (by decide) (by decide) ht hf hh
  · exact Lift.B3329.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=3330) (by decide) (by decide) ht hf hh
  · exact Lift.B3331.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3332) (by decide) (by decide) ht hf hh
  · exact Lift.B3333.checked budget ht hf hs hh hd
  · exact Lift.B3334.checked budget ht hf hs hh hd
  · exact Lift.B3335.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3336) (by decide) (by decide) ht hf hh
  · exact Lift.B3337.checked budget ht hf hs hh hd
  · exact Lift.B3338.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=3339) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=3340) (by decide) (by decide) ht hf hh
  · exact Lift.B3341.checked budget ht hf hs hh hd
  · exact Lift.B3342.checked budget ht hf hs hh hd
  · exact Lift.B3343.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3344) (by decide) (by decide) ht hf hh
  · exact Lift.B3345.checked budget ht hf hs hh hd
  · exact Lift.B3346.checked budget ht hf hs hh hd
  · exact Lift.B3347.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3348) (by decide) (by decide) ht hf hh
  · exact Lift.B3349.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=3350) (by decide) (by decide) ht hf hh
  · exact Lift.B3351.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3352) (by decide) (by decide) ht hf hh
  · exact Lift.B3353.checked budget ht hf hs hh hd
  · exact Lift.B3354.checked budget ht hf hs hh hd
  · exact Lift.B3355.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3356) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=3357) (by decide) (by decide) ht hf hh
  · exact Lift.B3358.checked budget ht hf hs hh hd
  · exact Lift.B3359.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3360) (by decide) (by decide) ht hf hh
  · exact Lift.B3361.checked budget ht hf hs hh hd
  · exact squareFactor (p:=41) (b:=3362) (by decide) (by decide) ht hf hh
  · exact Lift.B3363.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3364) (by decide) (by decide) ht hf hh
  · exact Lift.B3365.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=3366) (by decide) (by decide) ht hf hh
  · exact Lift.B3367.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3368) (by decide) (by decide) ht hf hh
  · exact Lift.B3369.checked budget ht hf hs hh hd
  · exact Lift.B3370.checked budget ht hf hs hh hd
  · exact Lift.B3371.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3372) (by decide) (by decide) ht hf hh
  · exact Lift.B3373.checked budget ht hf hs hh hd
  · exact Lift.B3374.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=3375) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=3376) (by decide) (by decide) ht hf hh
  · exact Lift.B3377.checked budget ht hf hs hh hd
  · exact Lift.B3378.checked budget ht hf hs hh hd
  · exact Lift.B3379.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3380) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=7) (b:=3381) (by decide) (by decide) ht hf hh
  · exact Lift.B3382.checked budget ht hf hs hh hd
  · exact Lift.B3383.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3384) (by decide) (by decide) ht hf hh
  · exact Lift.B3385.checked budget ht hf hs hh hd
  · exact Lift.B3386.checked budget ht hf hs hh hd
  · exact Lift.B3387.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3388) (by decide) (by decide) ht hf hh
  · exact Lift.B3389.checked budget ht hf hs hh hd
  · exact Lift.B3390.checked budget ht hf hs hh hd
  · exact Lift.B3391.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3392) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=3393) (by decide) (by decide) ht hf hh
  · exact Lift.B3394.checked budget ht hf hs hh hd
  · exact Lift.B3395.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3396) (by decide) (by decide) ht hf hh
  · exact Lift.B3397.checked budget ht hf hs hh hd
  · exact Lift.B3398.checked budget ht hf hs hh hd
  · exact Lift.B3399.checked budget ht hf hs hh hd

end Erdos364.Finite
#print axioms Erdos364.Finite.block3300
#check Erdos364.Finite.block3300
