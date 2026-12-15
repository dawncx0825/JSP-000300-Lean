import JSP300.Partition
import JSP300.LiftRun3100
import JSP300.SieveHeads3100

namespace Erdos364.Finite
open Sieve.Approx.Band

theorem block3100 (budget : Three.Budget) : Block 3100 3200 := by
  intro b hl hu n a ht hf hh
  obtain ⟨c,d,hs⟩ := decompose (by omega : 0 < n+1) ht.right
  rcases le_or_gt d (threshold b) with hd|hd
  · exact Heads3100.checked hl hu hf.sf ht hf hs hh hd
  interval_cases b
  · exact squareFactor (p:=2) (b:=3100) (by decide) (by decide) ht hf hh
  · exact Lift.B3101.checked budget ht hf hs hh hd
  · exact Lift.B3102.checked budget ht hf hs hh hd
  · exact Lift.B3103.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3104) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=3105) (by decide) (by decide) ht hf hh
  · exact Lift.B3106.checked budget ht hf hs hh hd
  · exact Lift.B3107.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3108) (by decide) (by decide) ht hf hh
  · exact Lift.B3109.checked budget ht hf hs hh hd
  · exact Lift.B3110.checked budget ht hf hs hh hd
  · exact Lift.B3111.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3112) (by decide) (by decide) ht hf hh
  · exact Lift.B3113.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=3114) (by decide) (by decide) ht hf hh
  · exact Lift.B3115.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3116) (by decide) (by decide) ht hf hh
  · exact Lift.B3117.checked budget ht hf hs hh hd
  · exact Lift.B3118.checked budget ht hf hs hh hd
  · exact Lift.B3119.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3120) (by decide) (by decide) ht hf hh
  · exact Lift.B3121.checked budget ht hf hs hh hd
  · exact Lift.B3122.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=3123) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=3124) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=5) (b:=3125) (by decide) (by decide) ht hf hh
  · exact Lift.B3126.checked budget ht hf hs hh hd
  · exact Lift.B3127.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3128) (by decide) (by decide) ht hf hh
  · exact Lift.B3129.checked budget ht hf hs hh hd
  · exact Lift.B3130.checked budget ht hf hs hh hd
  · exact Lift.B3131.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3132) (by decide) (by decide) ht hf hh
  · exact Lift.B3133.checked budget ht hf hs hh hd
  · exact Lift.B3134.checked budget ht hf hs hh hd
  · exact Lift.B3135.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3136) (by decide) (by decide) ht hf hh
  · exact Lift.B3137.checked budget ht hf hs hh hd
  · exact Lift.B3138.checked budget ht hf hs hh hd
  · exact Lift.B3139.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3140) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=3141) (by decide) (by decide) ht hf hh
  · exact Lift.B3142.checked budget ht hf hs hh hd
  · exact Lift.B3143.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3144) (by decide) (by decide) ht hf hh
  · exact Lift.B3145.checked budget ht hf hs hh hd
  · exact squareFactor (p:=11) (b:=3146) (by decide) (by decide) ht hf hh
  · exact Lift.B3147.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3148) (by decide) (by decide) ht hf hh
  · exact Lift.B3149.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=3150) (by decide) (by decide) ht hf hh
  · exact Lift.B3151.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3152) (by decide) (by decide) ht hf hh
  · exact Lift.B3153.checked budget ht hf hs hh hd
  · exact Lift.B3154.checked budget ht hf hs hh hd
  · exact Lift.B3155.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3156) (by decide) (by decide) ht hf hh
  · exact Lift.B3157.checked budget ht hf hs hh hd
  · exact Lift.B3158.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=3159) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=3160) (by decide) (by decide) ht hf hh
  · exact Lift.B3161.checked budget ht hf hs hh hd
  · exact Lift.B3162.checked budget ht hf hs hh hd
  · exact Lift.B3163.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3164) (by decide) (by decide) ht hf hh
  · exact Lift.B3165.checked budget ht hf hs hh hd
  · exact Lift.B3166.checked budget ht hf hs hh hd
  · exact Lift.B3167.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3168) (by decide) (by decide) ht hf hh
  · exact Lift.B3169.checked budget ht hf hs hh hd
  · exact Lift.B3170.checked budget ht hf hs hh hd
  · exact Lift.B3171.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3172) (by decide) (by decide) ht hf hh
  · exact Lift.B3173.checked budget ht hf hs hh hd
  · exact squareFactor (p:=23) (b:=3174) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=5) (b:=3175) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=3176) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=3177) (by decide) (by decide) ht hf hh
  · exact Lift.B3178.checked budget ht hf hs hh hd
  · exact squareFactor (p:=17) (b:=3179) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=3180) (by decide) (by decide) ht hf hh
  · exact Lift.B3181.checked budget ht hf hs hh hd
  · exact Lift.B3182.checked budget ht hf hs hh hd
  · exact Lift.B3183.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3184) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=7) (b:=3185) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=3186) (by decide) (by decide) ht hf hh
  · exact Lift.B3187.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3188) (by decide) (by decide) ht hf hh
  · exact Lift.B3189.checked budget ht hf hs hh hd
  · exact Lift.B3190.checked budget ht hf hs hh hd
  · exact Lift.B3191.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3192) (by decide) (by decide) ht hf hh
  · exact Lift.B3193.checked budget ht hf hs hh hd
  · exact Lift.B3194.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=3195) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=3196) (by decide) (by decide) ht hf hh
  · exact Lift.B3197.checked budget ht hf hs hh hd
  · exact Lift.B3198.checked budget ht hf hs hh hd
  · exact Lift.B3199.checked budget ht hf hs hh hd

end Erdos364.Finite
#print axioms Erdos364.Finite.block3100
#check Erdos364.Finite.block3100
