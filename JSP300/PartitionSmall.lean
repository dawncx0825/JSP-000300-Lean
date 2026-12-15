import JSP300.ThreeHeadAudit
import JSP300.Fraction2
import JSP300.Partition3
import JSP300.Partition

namespace Erdos364.Finite

theorem block2 (hb : Three.Budget) : Block 2 5 := by
  intro b hl hu n a ht f hh
  obtain ⟨c,d,u⟩ := decompose (by omega : 0 < n+1) ht.right
  interval_cases b
  · exact Three.finish_two hb Fraction.B2.checked ht f u
  · exact case3 hb ht f hh
  · exact squareFactor (p:=2) (b:=4) (by decide) (by decide) ht f hh

end Erdos364.Finite
#print axioms Erdos364.Finite.block2
