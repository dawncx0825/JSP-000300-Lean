import JSP300.Partition
import JSP300.LiftRun3000
import JSP300.SieveHeads3000

namespace Erdos364.Finite
open Sieve.Approx.Band

theorem block3000 (budget : Three.Budget) : Block 3000 3100 := by
  intro b hl hu n a ht hf hh
  obtain ⟨c,d,hs⟩ := decompose (by omega : 0 < n+1) ht.right
  rcases le_or_gt d (threshold b) with hd|hd
  · exact Heads3000.checked hl hu hf.sf ht hf hs hh hd
  interval_cases b
  · exact squareFactor (p:=2) (b:=3000) (by decide) (by decide) ht hf hh
  · exact Lift.B3001.checked budget ht hf hs hh hd
  · exact Lift.B3002.checked budget ht hf hs hh hd
  · exact Lift.B3003.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3004) (by decide) (by decide) ht hf hh
  · exact Lift.B3005.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=3006) (by decide) (by decide) ht hf hh
  · exact Lift.B3007.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3008) (by decide) (by decide) ht hf hh
  · exact Lift.B3009.checked budget ht hf hs hh hd
  · exact Lift.B3010.checked budget ht hf hs hh hd
  · exact Lift.B3011.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3012) (by decide) (by decide) ht hf hh
  · exact Lift.B3013.checked budget ht hf hs hh hd
  · exact Lift.B3014.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=3015) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=3016) (by decide) (by decide) ht hf hh
  · exact Lift.B3017.checked budget ht hf hs hh hd
  · exact Lift.B3018.checked budget ht hf hs hh hd
  · exact Lift.B3019.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3020) (by decide) (by decide) ht hf hh
  · exact Lift.B3021.checked budget ht hf hs hh hd
  · exact Lift.B3022.checked budget ht hf hs hh hd
  · exact Lift.B3023.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3024) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=5) (b:=3025) (by decide) (by decide) ht hf hh
  · exact Lift.B3026.checked budget ht hf hs hh hd
  · exact Lift.B3027.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3028) (by decide) (by decide) ht hf hh
  · exact Lift.B3029.checked budget ht hf hs hh hd
  · exact Lift.B3030.checked budget ht hf hs hh hd
  · exact Lift.B3031.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3032) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=3033) (by decide) (by decide) ht hf hh
  · exact Lift.B3034.checked budget ht hf hs hh hd
  · exact Lift.B3035.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3036) (by decide) (by decide) ht hf hh
  · exact Lift.B3037.checked budget ht hf hs hh hd
  · exact squareFactor (p:=7) (b:=3038) (by decide) (by decide) ht hf hh
  · exact Lift.B3039.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3040) (by decide) (by decide) ht hf hh
  · exact Lift.B3041.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=3042) (by decide) (by decide) ht hf hh
  · exact Lift.B3043.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3044) (by decide) (by decide) ht hf hh
  · exact Lift.B3045.checked budget ht hf hs hh hd
  · exact Lift.B3046.checked budget ht hf hs hh hd
  · exact Lift.B3047.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3048) (by decide) (by decide) ht hf hh
  · exact Lift.B3049.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=3050) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=3051) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=3052) (by decide) (by decide) ht hf hh
  · exact Lift.B3053.checked budget ht hf hs hh hd
  · exact Lift.B3054.checked budget ht hf hs hh hd
  · exact Lift.B3055.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3056) (by decide) (by decide) ht hf hh
  · exact Lift.B3057.checked budget ht hf hs hh hd
  · exact Lift.B3058.checked budget ht hf hs hh hd
  · exact Lift.B3059.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3060) (by decide) (by decide) ht hf hh
  · exact Lift.B3061.checked budget ht hf hs hh hd
  · exact Lift.B3062.checked budget ht hf hs hh hd
  · exact Lift.B3063.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3064) (by decide) (by decide) ht hf hh
  · exact Lift.B3065.checked budget ht hf hs hh hd
  · exact Lift.B3066.checked budget ht hf hs hh hd
  · exact Lift.B3067.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3068) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=3069) (by decide) (by decide) ht hf hh
  · exact Lift.B3070.checked budget ht hf hs hh hd
  · exact Lift.B3071.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3072) (by decide) (by decide) ht hf hh
  · exact Lift.B3073.checked budget ht hf hs hh hd
  · exact Lift.B3074.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=3075) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=3076) (by decide) (by decide) ht hf hh
  · exact Lift.B3077.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=3078) (by decide) (by decide) ht hf hh
  · exact Lift.B3079.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3080) (by decide) (by decide) ht hf hh
  · exact Lift.B3081.checked budget ht hf hs hh hd
  · exact Lift.B3082.checked budget ht hf hs hh hd
  · exact Lift.B3083.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3084) (by decide) (by decide) ht hf hh
  · exact Lift.B3085.checked budget ht hf hs hh hd
  · exact Lift.B3086.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=3087) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=3088) (by decide) (by decide) ht hf hh
  · exact Lift.B3089.checked budget ht hf hs hh hd
  · exact Lift.B3090.checked budget ht hf hs hh hd
  · exact Lift.B3091.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3092) (by decide) (by decide) ht hf hh
  · exact Lift.B3093.checked budget ht hf hs hh hd
  · exact Lift.B3094.checked budget ht hf hs hh hd
  · exact Lift.B3095.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=3096) (by decide) (by decide) ht hf hh
  · exact Lift.B3097.checked budget ht hf hs hh hd
  · exact Lift.B3098.checked budget ht hf hs hh hd
  · exact Lift.B3099.checked budget ht hf hs hh hd

end Erdos364.Finite
#print axioms Erdos364.Finite.block3000
#check Erdos364.Finite.block3000
