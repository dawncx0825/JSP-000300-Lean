import JSP300.Partition
import JSP300.LiftRun2800
import JSP300.SieveHeads2800

namespace Erdos364.Finite
open Sieve.Approx.Band

theorem block2800 (budget : Three.Budget) : Block 2800 2900 := by
  intro b hl hu n a ht hf hh
  obtain ⟨c,d,hs⟩ := decompose (by omega : 0 < n+1) ht.right
  rcases le_or_gt d (threshold b) with hd|hd
  · exact Heads2800.checked hl hu hf.sf ht hf hs hh hd
  interval_cases b
  · exact squareFactor (p:=2) (b:=2800) (by decide) (by decide) ht hf hh
  · exact Lift.B2801.checked budget ht hf hs hh hd
  · exact Lift.B2802.checked budget ht hf hs hh hd
  · exact Lift.B2803.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2804) (by decide) (by decide) ht hf hh
  · exact Lift.B2805.checked budget ht hf hs hh hd
  · exact Lift.B2806.checked budget ht hf hs hh hd
  · exact Lift.B2807.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2808) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=53) (b:=2809) (by decide) (by decide) ht hf hh
  · exact Lift.B2810.checked budget ht hf hs hh hd
  · exact Lift.B2811.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2812) (by decide) (by decide) ht hf hh
  · exact Lift.B2813.checked budget ht hf hs hh hd
  · exact Lift.B2814.checked budget ht hf hs hh hd
  · exact Lift.B2815.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2816) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=2817) (by decide) (by decide) ht hf hh
  · exact Lift.B2818.checked budget ht hf hs hh hd
  · exact Lift.B2819.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2820) (by decide) (by decide) ht hf hh
  · exact Lift.B2821.checked budget ht hf hs hh hd
  · exact Lift.B2822.checked budget ht hf hs hh hd
  · exact Lift.B2823.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2824) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=5) (b:=2825) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=2826) (by decide) (by decide) ht hf hh
  · exact Lift.B2827.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2828) (by decide) (by decide) ht hf hh
  · exact Lift.B2829.checked budget ht hf hs hh hd
  · exact Lift.B2830.checked budget ht hf hs hh hd
  · exact Lift.B2831.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2832) (by decide) (by decide) ht hf hh
  · exact Lift.B2833.checked budget ht hf hs hh hd
  · exact Lift.B2834.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=2835) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=2836) (by decide) (by decide) ht hf hh
  · exact Lift.B2837.checked budget ht hf hs hh hd
  · exact Lift.B2838.checked budget ht hf hs hh hd
  · exact Lift.B2839.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2840) (by decide) (by decide) ht hf hh
  · exact Lift.B2841.checked budget ht hf hs hh hd
  · exact squareFactor (p:=7) (b:=2842) (by decide) (by decide) ht hf hh
  · exact Lift.B2843.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2844) (by decide) (by decide) ht hf hh
  · exact Lift.B2845.checked budget ht hf hs hh hd
  · exact Lift.B2846.checked budget ht hf hs hh hd
  · exact Lift.B2847.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2848) (by decide) (by decide) ht hf hh
  · exact Lift.B2849.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=2850) (by decide) (by decide) ht hf hh
  · exact Lift.B2851.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2852) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=2853) (by decide) (by decide) ht hf hh
  · exact Lift.B2854.checked budget ht hf hs hh hd
  · exact Lift.B2855.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2856) (by decide) (by decide) ht hf hh
  · exact Lift.B2857.checked budget ht hf hs hh hd
  · exact Lift.B2858.checked budget ht hf hs hh hd
  · exact Lift.B2859.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2860) (by decide) (by decide) ht hf hh
  · exact Lift.B2861.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=2862) (by decide) (by decide) ht hf hh
  · exact Lift.B2863.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2864) (by decide) (by decide) ht hf hh
  · exact Lift.B2865.checked budget ht hf hs hh hd
  · exact Lift.B2866.checked budget ht hf hs hh hd
  · exact Lift.B2867.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2868) (by decide) (by decide) ht hf hh
  · exact Lift.B2869.checked budget ht hf hs hh hd
  · exact Lift.B2870.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=2871) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=2872) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=13) (b:=2873) (by decide) (by decide) ht hf hh
  · exact Lift.B2874.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=2875) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=2876) (by decide) (by decide) ht hf hh
  · exact Lift.B2877.checked budget ht hf hs hh hd
  · exact Lift.B2878.checked budget ht hf hs hh hd
  · exact Lift.B2879.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2880) (by decide) (by decide) ht hf hh
  · exact Lift.B2881.checked budget ht hf hs hh hd
  · exact Lift.B2882.checked budget ht hf hs hh hd
  · exact squareFactor (p:=31) (b:=2883) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=2884) (by decide) (by decide) ht hf hh
  · exact Lift.B2885.checked budget ht hf hs hh hd
  · exact Lift.B2886.checked budget ht hf hs hh hd
  · exact Lift.B2887.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2888) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=2889) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=17) (b:=2890) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=7) (b:=2891) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=2892) (by decide) (by decide) ht hf hh
  · exact Lift.B2893.checked budget ht hf hs hh hd
  · exact Lift.B2894.checked budget ht hf hs hh hd
  · exact Lift.B2895.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2896) (by decide) (by decide) ht hf hh
  · exact Lift.B2897.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=2898) (by decide) (by decide) ht hf hh
  · exact Lift.B2899.checked budget ht hf hs hh hd

end Erdos364.Finite
#print axioms Erdos364.Finite.block2800
#check Erdos364.Finite.block2800
