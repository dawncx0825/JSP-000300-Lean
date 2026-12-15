import JSP300.Partition
import JSP300.LiftRun128
import JSP300.SieveHeads128

namespace Erdos364.Finite
open Sieve.Approx.Band

theorem block128 (budget : Three.Budget) : Block 128 257 := by
  intro b hl hu n a ht hf hh
  obtain ⟨c,d,hs⟩ := decompose (by omega : 0 < n+1) ht.right
  rcases le_or_gt d (threshold b) with hd|hd
  · exact Heads128.checked hl hu hf.sf ht hf hs hh hd
  interval_cases b
  · exact squareFactor (p:=2) (b:=128) (by decide) (by decide) ht hf hh
  · exact Lift.B129.checked budget ht hf hs hh hd
  · exact Lift.B130.checked budget ht hf hs hh hd
  · exact Lift.B131.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=132) (by decide) (by decide) ht hf hh
  · exact Lift.B133.checked budget ht hf hs hh hd
  · exact Lift.B134.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=135) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=136) (by decide) (by decide) ht hf hh
  · exact Lift.B137.checked budget ht hf hs hh hd
  · exact Lift.B138.checked budget ht hf hs hh hd
  · exact Lift.B139.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=140) (by decide) (by decide) ht hf hh
  · exact Lift.B141.checked budget ht hf hs hh hd
  · exact Lift.B142.checked budget ht hf hs hh hd
  · exact Lift.B143.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=144) (by decide) (by decide) ht hf hh
  · exact Lift.B145.checked budget ht hf hs hh hd
  · exact Lift.B146.checked budget ht hf hs hh hd
  · exact squareFactor (p:=7) (b:=147) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=148) (by decide) (by decide) ht hf hh
  · exact Lift.B149.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=150) (by decide) (by decide) ht hf hh
  · exact Lift.B151.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=152) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=153) (by decide) (by decide) ht hf hh
  · exact Lift.B154.checked budget ht hf hs hh hd
  · exact Lift.B155.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=156) (by decide) (by decide) ht hf hh
  · exact Lift.B157.checked budget ht hf hs hh hd
  · exact Lift.B158.checked budget ht hf hs hh hd
  · exact Lift.B159.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=160) (by decide) (by decide) ht hf hh
  · exact Lift.B161.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=162) (by decide) (by decide) ht hf hh
  · exact Lift.B163.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=164) (by decide) (by decide) ht hf hh
  · exact Lift.B165.checked budget ht hf hs hh hd
  · exact Lift.B166.checked budget ht hf hs hh hd
  · exact Lift.B167.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=168) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=13) (b:=169) (by decide) (by decide) ht hf hh
  · exact Lift.B170.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=171) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=172) (by decide) (by decide) ht hf hh
  · exact Lift.B173.checked budget ht hf hs hh hd
  · exact Lift.B174.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=175) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=176) (by decide) (by decide) ht hf hh
  · exact Lift.B177.checked budget ht hf hs hh hd
  · exact Lift.B178.checked budget ht hf hs hh hd
  · exact Lift.B179.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=180) (by decide) (by decide) ht hf hh
  · exact Lift.B181.checked budget ht hf hs hh hd
  · exact Lift.B182.checked budget ht hf hs hh hd
  · exact Lift.B183.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=184) (by decide) (by decide) ht hf hh
  · exact Lift.B185.checked budget ht hf hs hh hd
  · exact Lift.B186.checked budget ht hf hs hh hd
  · exact Lift.B187.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=188) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=189) (by decide) (by decide) ht hf hh
  · exact Lift.B190.checked budget ht hf hs hh hd
  · exact Lift.B191.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=192) (by decide) (by decide) ht hf hh
  · exact Lift.B193.checked budget ht hf hs hh hd
  · exact Lift.B194.checked budget ht hf hs hh hd
  · exact Lift.B195.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=196) (by decide) (by decide) ht hf hh
  · exact Lift.B197.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=198) (by decide) (by decide) ht hf hh
  · exact Lift.B199.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=200) (by decide) (by decide) ht hf hh
  · exact Lift.B201.checked budget ht hf hs hh hd
  · exact Lift.B202.checked budget ht hf hs hh hd
  · exact Lift.B203.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=204) (by decide) (by decide) ht hf hh
  · exact Lift.B205.checked budget ht hf hs hh hd
  · exact Lift.B206.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=207) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=208) (by decide) (by decide) ht hf hh
  · exact Lift.B209.checked budget ht hf hs hh hd
  · exact Lift.B210.checked budget ht hf hs hh hd
  · exact Lift.B211.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=212) (by decide) (by decide) ht hf hh
  · exact Lift.B213.checked budget ht hf hs hh hd
  · exact Lift.B214.checked budget ht hf hs hh hd
  · exact Lift.B215.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=216) (by decide) (by decide) ht hf hh
  · exact Lift.B217.checked budget ht hf hs hh hd
  · exact Lift.B218.checked budget ht hf hs hh hd
  · exact Lift.B219.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=220) (by decide) (by decide) ht hf hh
  · exact Lift.B221.checked budget ht hf hs hh hd
  · exact Lift.B222.checked budget ht hf hs hh hd
  · exact Lift.B223.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=224) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=225) (by decide) (by decide) ht hf hh
  · exact Lift.B226.checked budget ht hf hs hh hd
  · exact Lift.B227.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=228) (by decide) (by decide) ht hf hh
  · exact Lift.B229.checked budget ht hf hs hh hd
  · exact Lift.B230.checked budget ht hf hs hh hd
  · exact Lift.B231.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=232) (by decide) (by decide) ht hf hh
  · exact Lift.B233.checked budget ht hf hs hh hd
  · exact squareFactor (p:=3) (b:=234) (by decide) (by decide) ht hf hh
  · exact Lift.B235.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=236) (by decide) (by decide) ht hf hh
  · exact Lift.B237.checked budget ht hf hs hh hd
  · exact Lift.B238.checked budget ht hf hs hh hd
  · exact Lift.B239.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=240) (by decide) (by decide) ht hf hh
  · exact Lift.B241.checked budget ht hf hs hh hd
  · exact squareFactor (p:=11) (b:=242) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=3) (b:=243) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=2) (b:=244) (by decide) (by decide) ht hf hh
  · exact squareFactor (p:=7) (b:=245) (by decide) (by decide) ht hf hh
  · exact Lift.B246.checked budget ht hf hs hh hd
  · exact Lift.B247.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=248) (by decide) (by decide) ht hf hh
  · exact Lift.B249.checked budget ht hf hs hh hd
  · exact squareFactor (p:=5) (b:=250) (by decide) (by decide) ht hf hh
  · exact Lift.B251.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=252) (by decide) (by decide) ht hf hh
  · exact Lift.B253.checked budget ht hf hs hh hd
  · exact Lift.B254.checked budget ht hf hs hh hd
  · exact Lift.B255.checked budget ht hf hs hh hd
  · exact squareFactor (p:=2) (b:=256) (by decide) (by decide) ht hf hh

end Erdos364.Finite
#print axioms Erdos364.Finite.block128
#check Erdos364.Finite.block128
