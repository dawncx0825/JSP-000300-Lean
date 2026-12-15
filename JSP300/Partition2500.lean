import JSP300.Partition
import JSP300.LiftRun2500
import JSP300.SieveHeads2500

namespace Erdos364.Finite
open Sieve.Approx.Band

theorem block2500 (budget : Three.Budget) : Block 2500 2600 := by
  intro b hl hu n a ht hf hh
  obtain ⟨c,d,hs⟩ := decompose (by omega : 0 < n+1) ht.right
  rcases le_or_gt d (threshold b) with hd|hd
  · exact Heads2500.checked hl hu hf.sf ht hf hs hh hd
  interval_cases b
  · exact squareFactor (p:=2) (b:=2500) (by decide) (by decide) ht hf hh
  · exact Lift.B2501.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=2502) (by decide) (by decide) ht hf hh
  · exact Lift.B2503.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2504) (by decide) (by decide) ht hf hh
  · exact Lift.B2505.checked budget ht hf hs hh hd
  · exact Lift.B2506.checked budget ht hf hs hh hd
  · exact Lift.B2507.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2508) (by decide) (by decide) ht hf hh
  · exact Lift.B2509.checked budget ht hf hs hh hd
  · exact Lift.B2510.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=2511) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=2512) (by decide) (by decide) ht hf hh
  · exact Lift.B2513.checked budget ht hf hs hh hd
  · exact Lift.B2514.checked budget ht hf hs hh hd
  · exact Lift.B2515.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2516) (by decide) (by decide) ht hf hh
  · exact Lift.B2517.checked budget ht hf hs hh hd
  · exact Lift.B2518.checked budget ht hf hs hh hd
  · exact Lift.B2519.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2520) (by decide) (by decide) ht hf hh
  · exact Lift.B2521.checked budget ht hf hs hh hd
  · exact Lift.B2522.checked budget ht hf hs hh hd
  · exact squareFactor (p:=29) (b:=2523) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=2524) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=5) (b:=2525) (by decide) (by decide) ht hf hh
  · exact Lift.B2526.checked budget ht hf hs hh hd
  · exact squareFactor (p:=19) (b:=2527) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=2528) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=2529) (by decide) (by decide) ht hf hh
  · exact Lift.B2530.checked budget ht hf hs hh hd
  · exact Lift.B2531.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2532) (by decide) (by decide) ht hf hh
  · exact Lift.B2533.checked budget ht hf hs hh hd
  · exact Lift.B2534.checked budget ht hf hs hh hd
  · exact squareFactor (p:=13) (b:=2535) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=2536) (by decide) (by decide) ht hf hh
  · exact Lift.B2537.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=2538) (by decide) (by decide) ht hf hh
  · exact Lift.B2539.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2540) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=11) (b:=2541) (by decide) (by decide) ht hf hh
  · exact Lift.B2542.checked budget ht hf hs hh hd
  · exact Lift.B2543.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2544) (by decide) (by decide) ht hf hh
  · exact Lift.B2545.checked budget ht hf hs hh hd
  · exact Lift.B2546.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=2547) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=2548) (by decide) (by decide) ht hf hh
  · exact Lift.B2549.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=2550) (by decide) (by decide) ht hf hh
  · exact Lift.B2551.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2552) (by decide) (by decide) ht hf hh
  · exact Lift.B2553.checked budget ht hf hs hh hd
  · exact Lift.B2554.checked budget ht hf hs hh hd
  · exact Lift.B2555.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2556) (by decide) (by decide) ht hf hh
  · exact Lift.B2557.checked budget ht hf hs hh hd
  · exact Lift.B2558.checked budget ht hf hs hh hd
  · exact Lift.B2559.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2560) (by decide) (by decide) ht hf hh
  · exact Lift.B2561.checked budget ht hf hs hh hd
  · exact Lift.B2562.checked budget ht hf hs hh hd
  · exact Lift.B2563.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2564) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=2565) (by decide) (by decide) ht hf hh
  · exact Lift.B2566.checked budget ht hf hs hh hd
  · exact Lift.B2567.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2568) (by decide) (by decide) ht hf hh
  · exact Lift.B2569.checked budget ht hf hs hh hd
  · exact Lift.B2570.checked budget ht hf hs hh hd
  · exact Lift.B2571.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2572) (by decide) (by decide) ht hf hh
  · exact Lift.B2573.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=2574) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=5) (b:=2575) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=2576) (by decide) (by decide) ht hf hh
  · exact Lift.B2577.checked budget ht hf hs hh hd
  · exact Lift.B2578.checked budget ht hf hs hh hd
  · exact Lift.B2579.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2580) (by decide) (by decide) ht hf hh
  · exact Lift.B2581.checked budget ht hf hs hh hd
  · exact Lift.B2582.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=2583) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=2584) (by decide) (by decide) ht hf hh
  · exact Lift.B2585.checked budget ht hf hs hh hd
  · exact Lift.B2586.checked budget ht hf hs hh hd
  · exact Lift.B2587.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2588) (by decide) (by decide) ht hf hh
  · exact Lift.B2589.checked budget ht hf hs hh hd
  · exact Lift.B2590.checked budget ht hf hs hh hd
  · exact Lift.B2591.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2592) (by decide) (by decide) ht hf hh
  · exact Lift.B2593.checked budget ht hf hs hh hd
  · exact Lift.B2594.checked budget ht hf hs hh hd
  · exact Lift.B2595.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2596) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=7) (b:=2597) (by decide) (by decide) ht hf hh
  · exact Lift.B2598.checked budget ht hf hs hh hd
  · exact Lift.B2599.checked budget ht hf hs hh hd

end Erdos364.Finite
#print axioms Erdos364.Finite.block2500
#check Erdos364.Finite.block2500
