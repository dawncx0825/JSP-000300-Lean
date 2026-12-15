import JSP300.Partition
import JSP300.LiftRun2200
import JSP300.SieveHeads2200

namespace Erdos364.Finite
open Sieve.Approx.Band

theorem block2200 (budget : Three.Budget) : Block 2200 2300 := by
  intro b hl hu n a ht hf hh
  obtain ⟨c,d,hs⟩ := decompose (by omega : 0 < n+1) ht.right
  rcases le_or_gt d (threshold b) with hd|hd
  · exact Heads2200.checked hl hu hf.sf ht hf hs hh hd
  interval_cases b
  · exact squareFactor (p:=2) (b:=2200) (by decide) (by decide) ht hf hh
  · exact Lift.B2201.checked budget ht hf hs hh hd
  · exact Lift.B2202.checked budget ht hf hs hh hd
  · exact Lift.B2203.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2204) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=2205) (by decide) (by decide) ht hf hh
  · exact Lift.B2206.checked budget ht hf hs hh hd
  · exact Lift.B2207.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2208) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=47) (b:=2209) (by decide) (by decide) ht hf hh
  · exact Lift.B2210.checked budget ht hf hs hh hd
  · exact Lift.B2211.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2212) (by decide) (by decide) ht hf hh
  · exact Lift.B2213.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=2214) (by decide) (by decide) ht hf hh
  · exact Lift.B2215.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2216) (by decide) (by decide) ht hf hh
  · exact Lift.B2217.checked budget ht hf hs hh hd
  · exact Lift.B2218.checked budget ht hf hs hh hd
  · exact Lift.B2219.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2220) (by decide) (by decide) ht hf hh
  · exact Lift.B2221.checked budget ht hf hs hh hd
  · exact Lift.B2222.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=2223) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=2224) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=5) (b:=2225) (by decide) (by decide) ht hf hh
  · exact Lift.B2226.checked budget ht hf hs hh hd
  · exact Lift.B2227.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2228) (by decide) (by decide) ht hf hh
  · exact Lift.B2229.checked budget ht hf hs hh hd
  · exact Lift.B2230.checked budget ht hf hs hh hd
  · exact Lift.B2231.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2232) (by decide) (by decide) ht hf hh
  · exact Lift.B2233.checked budget ht hf hs hh hd
  · exact Lift.B2234.checked budget ht hf hs hh hd
  · exact Lift.B2235.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2236) (by decide) (by decide) ht hf hh
  · exact Lift.B2237.checked budget ht hf hs hh hd
  · exact Lift.B2238.checked budget ht hf hs hh hd
  · exact Lift.B2239.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2240) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=2241) (by decide) (by decide) ht hf hh
  · exact Lift.B2242.checked budget ht hf hs hh hd
  · exact Lift.B2243.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2244) (by decide) (by decide) ht hf hh
  · exact Lift.B2245.checked budget ht hf hs hh hd
  · exact Lift.B2246.checked budget ht hf hs hh hd
  · exact Lift.B2247.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2248) (by decide) (by decide) ht hf hh
  · exact Lift.B2249.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=2250) (by decide) (by decide) ht hf hh
  · exact Lift.B2251.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2252) (by decide) (by decide) ht hf hh
  · exact Lift.B2253.checked budget ht hf hs hh hd
  · exact squareFactor (p:=7) (b:=2254) (by decide) (by decide) ht hf hh
  · exact Lift.B2255.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2256) (by decide) (by decide) ht hf hh
  · exact Lift.B2257.checked budget ht hf hs hh hd
  · exact Lift.B2258.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=2259) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=2260) (by decide) (by decide) ht hf hh
  · exact Lift.B2261.checked budget ht hf hs hh hd
  · exact Lift.B2262.checked budget ht hf hs hh hd
  · exact Lift.B2263.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2264) (by decide) (by decide) ht hf hh
  · exact Lift.B2265.checked budget ht hf hs hh hd
  · exact Lift.B2266.checked budget ht hf hs hh hd
  · exact Lift.B2267.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2268) (by decide) (by decide) ht hf hh
  · exact Lift.B2269.checked budget ht hf hs hh hd
  · exact Lift.B2270.checked budget ht hf hs hh hd
  · exact Lift.B2271.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2272) (by decide) (by decide) ht hf hh
  · exact Lift.B2273.checked budget ht hf hs hh hd
  · exact Lift.B2274.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=2275) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=2276) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=2277) (by decide) (by decide) ht hf hh
  · exact Lift.B2278.checked budget ht hf hs hh hd
  · exact Lift.B2279.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2280) (by decide) (by decide) ht hf hh
  · exact Lift.B2281.checked budget ht hf hs hh hd
  · exact Lift.B2282.checked budget ht hf hs hh hd
  · exact Lift.B2283.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2284) (by decide) (by decide) ht hf hh
  · exact Lift.B2285.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=2286) (by decide) (by decide) ht hf hh
  · exact Lift.B2287.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2288) (by decide) (by decide) ht hf hh
  · exact Lift.B2289.checked budget ht hf hs hh hd
  · exact Lift.B2290.checked budget ht hf hs hh hd
  · exact Lift.B2291.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2292) (by decide) (by decide) ht hf hh
  · exact Lift.B2293.checked budget ht hf hs hh hd
  · exact Lift.B2294.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=2295) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=2296) (by decide) (by decide) ht hf hh
  · exact Lift.B2297.checked budget ht hf hs hh hd
  · exact Lift.B2298.checked budget ht hf hs hh hd
  · exact squareFactor (p:=11) (b:=2299) (by decide) (by decide) ht hf hh

end Erdos364.Finite
#print axioms Erdos364.Finite.block2200
#check Erdos364.Finite.block2200
