import JSP300.Partition
import JSP300.LiftRun2100
import JSP300.SieveHeads2100

namespace Erdos364.Finite
open Sieve.Approx.Band

theorem block2100 (budget : Three.Budget) : Block 2100 2200 := by
  intro b hl hu n a ht hf hh
  obtain ⟨c,d,hs⟩ := decompose (by omega : 0 < n+1) ht.right
  rcases le_or_gt d (threshold b) with hd|hd
  · exact Heads2100.checked hl hu hf.sf ht hf hs hh hd
  interval_cases b
  · exact squareFactor (p:=2) (b:=2100) (by decide) (by decide) ht hf hh
  · exact Lift.B2101.checked budget ht hf hs hh hd
  · exact Lift.B2102.checked budget ht hf hs hh hd
  · exact Lift.B2103.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2104) (by decide) (by decide) ht hf hh
  · exact Lift.B2105.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=2106) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=7) (b:=2107) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=2108) (by decide) (by decide) ht hf hh
  · exact Lift.B2109.checked budget ht hf hs hh hd
  · exact Lift.B2110.checked budget ht hf hs hh hd
  · exact Lift.B2111.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2112) (by decide) (by decide) ht hf hh
  · exact Lift.B2113.checked budget ht hf hs hh hd
  · exact Lift.B2114.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=2115) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=2116) (by decide) (by decide) ht hf hh
  · exact Lift.B2117.checked budget ht hf hs hh hd
  · exact Lift.B2118.checked budget ht hf hs hh hd
  · exact Lift.B2119.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2120) (by decide) (by decide) ht hf hh
  · exact Lift.B2121.checked budget ht hf hs hh hd
  · exact Lift.B2122.checked budget ht hf hs hh hd
  · exact Lift.B2123.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2124) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=5) (b:=2125) (by decide) (by decide) ht hf hh
  · exact Lift.B2126.checked budget ht hf hs hh hd
  · exact Lift.B2127.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2128) (by decide) (by decide) ht hf hh
  · exact Lift.B2129.checked budget ht hf hs hh hd
  · exact Lift.B2130.checked budget ht hf hs hh hd
  · exact Lift.B2131.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2132) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=2133) (by decide) (by decide) ht hf hh
  · exact Lift.B2134.checked budget ht hf hs hh hd
  · exact Lift.B2135.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2136) (by decide) (by decide) ht hf hh
  · exact Lift.B2137.checked budget ht hf hs hh hd
  · exact Lift.B2138.checked budget ht hf hs hh hd
  · exact Lift.B2139.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2140) (by decide) (by decide) ht hf hh
  · exact Lift.B2141.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=2142) (by decide) (by decide) ht hf hh
  · exact Lift.B2143.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2144) (by decide) (by decide) ht hf hh
  · exact Lift.B2145.checked budget ht hf hs hh hd
  · exact Lift.B2146.checked budget ht hf hs hh hd
  · exact Lift.B2147.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2148) (by decide) (by decide) ht hf hh
  · exact Lift.B2149.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=2150) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=2151) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=2152) (by decide) (by decide) ht hf hh
  · exact Lift.B2153.checked budget ht hf hs hh hd
  · exact Lift.B2154.checked budget ht hf hs hh hd
  · exact Lift.B2155.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2156) (by decide) (by decide) ht hf hh
  · exact Lift.B2157.checked budget ht hf hs hh hd
  · exact Lift.B2158.checked budget ht hf hs hh hd
  · exact Lift.B2159.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2160) (by decide) (by decide) ht hf hh
  · exact Lift.B2161.checked budget ht hf hs hh hd
  · exact Lift.B2162.checked budget ht hf hs hh hd
  · exact Lift.B2163.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2164) (by decide) (by decide) ht hf hh
  · exact Lift.B2165.checked budget ht hf hs hh hd
  · exact squareFactor (p:=19) (b:=2166) (by decide) (by decide) ht hf hh
  · exact Lift.B2167.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2168) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=2169) (by decide) (by decide) ht hf hh
  · exact Lift.B2170.checked budget ht hf hs hh hd
  · exact Lift.B2171.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2172) (by decide) (by decide) ht hf hh
  · exact Lift.B2173.checked budget ht hf hs hh hd
  · exact Lift.B2174.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=2175) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=2176) (by decide) (by decide) ht hf hh
  · exact Lift.B2177.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=2178) (by decide) (by decide) ht hf hh
  · exact Lift.B2179.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2180) (by decide) (by decide) ht hf hh
  · exact Lift.B2181.checked budget ht hf hs hh hd
  · exact Lift.B2182.checked budget ht hf hs hh hd
  · exact Lift.B2183.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2184) (by decide) (by decide) ht hf hh
  · exact Lift.B2185.checked budget ht hf hs hh hd
  · exact Lift.B2186.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=2187) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=2188) (by decide) (by decide) ht hf hh
  · exact Lift.B2189.checked budget ht hf hs hh hd
  · exact Lift.B2190.checked budget ht hf hs hh hd
  · exact Lift.B2191.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2192) (by decide) (by decide) ht hf hh
  · exact Lift.B2193.checked budget ht hf hs hh hd
  · exact Lift.B2194.checked budget ht hf hs hh hd
  · exact Lift.B2195.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=2196) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=13) (b:=2197) (by decide) (by decide) ht hf hh
  · exact Lift.B2198.checked budget ht hf hs hh hd
  · exact Lift.B2199.checked budget ht hf hs hh hd

end Erdos364.Finite
#print axioms Erdos364.Finite.block2100
#check Erdos364.Finite.block2100
