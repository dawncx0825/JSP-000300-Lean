import JSP300.FormB5
import JSP300.FormB6
import JSP300.FormB7
import JSP300.Partition
import JSP300.ThreeHeadSmall

namespace Erdos364.Finite
open Sieve.Approx.Band

theorem early (budget : Three.Budget) : Block 5 10 := by
  intro b hl hu n a ht f hh
  obtain ⟨c,d,s⟩ := decompose (by omega : 0 < n+1) ht.right
  rcases le_or_gt d (threshold b) with hd|hd
  · exact ThreeHead.small (by omega) (by omega) f.sf ht f s hh hd
  interval_cases b
  · exact Fraction.FormB5.checked budget ht f s hh hd
  · exact Fraction.FormB6.checked budget ht f s hh hd
  · exact Fraction.FormB7.checked budget ht f s hh hd
  · exact squareFactor (p:=2) (b:=8) (by decide) (by decide) ht f hh
  · exact squareFactor (p:=3) (b:=9) (by decide) (by decide) ht f hh
end Erdos364.Finite
#print axioms Erdos364.Finite.early
