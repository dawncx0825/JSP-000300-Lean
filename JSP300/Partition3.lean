import JSP300.ThreeHeadAudit
import JSP300.Fraction3
import JSP300.Partition

namespace Erdos364.Finite

theorem case3 (hb : Three.Budget) : Exclude 3 := by
  intro n a ht f _
  obtain ⟨c,d,u⟩ := decompose (by omega : 0 < n+1) ht.right
  exact Three.finish_three hb Fraction.B3.checked ht f u

end Erdos364.Finite
#print axioms Erdos364.Finite.case3
