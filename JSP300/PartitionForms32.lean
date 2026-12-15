import JSP300.FormB33
import JSP300.FormB34
import JSP300.FormB35
import JSP300.FormB37
import JSP300.FormB38
import JSP300.FormB39
import JSP300.FormB41
import JSP300.FormB42
import JSP300.FormB43
import JSP300.FormB46
import JSP300.FormB47
import JSP300.FormB51
import JSP300.FormB53
import JSP300.FormB55
import JSP300.FormB57
import JSP300.FormB58
import JSP300.FormB59
import JSP300.FormB61
import JSP300.FormB62
import JSP300.Partition
import JSP300.ThreeHeadSmall

namespace Erdos364.Finite
open Sieve.Approx.Band

theorem forms32 (budget : Three.Budget) : Block 32 64 := by
  intro b hl hu n a ht f hh
  obtain ⟨c,d,s⟩ := decompose (by omega : 0 < n+1) ht.right
  rcases le_or_gt d (threshold b) with hd|hd
  · exact ThreeHead.small (by omega) (by omega) f.sf ht f s hh hd
  interval_cases b
  · exact squareFactor (p:=2) (b:=32) (by decide) (by decide) ht f hh
  · exact Fraction.FormB33.checked budget ht f s hh hd
  · exact Fraction.FormB34.checked budget ht f s hh hd
  · exact Fraction.FormB35.checked budget ht f s hh hd
  · exact squareFactor (p:=2) (b:=36) (by decide) (by decide) ht f hh
  · exact Fraction.FormB37.checked budget ht f s hh hd
  · exact Fraction.FormB38.checked budget ht f s hh hd
  · exact Fraction.FormB39.checked budget ht f s hh hd
  · exact squareFactor (p:=2) (b:=40) (by decide) (by decide) ht f hh
  · exact Fraction.FormB41.checked budget ht f s hh hd
  · exact Fraction.FormB42.checked budget ht f s hh hd
  · exact Fraction.FormB43.checked budget ht f s hh hd
  · exact squareFactor (p:=2) (b:=44) (by decide) (by decide) ht f hh
  · exact squareFactor (p:=3) (b:=45) (by decide) (by decide) ht f hh
  · exact Fraction.FormB46.checked budget ht f s hh hd
  · exact Fraction.FormB47.checked budget ht f s hh hd
  · exact squareFactor (p:=2) (b:=48) (by decide) (by decide) ht f hh
  · exact squareFactor (p:=7) (b:=49) (by decide) (by decide) ht f hh
  · exact squareFactor (p:=5) (b:=50) (by decide) (by decide) ht f hh
  · exact Fraction.FormB51.checked budget ht f s hh hd
  · exact squareFactor (p:=2) (b:=52) (by decide) (by decide) ht f hh
  · exact Fraction.FormB53.checked budget ht f s hh hd
  · exact squareFactor (p:=3) (b:=54) (by decide) (by decide) ht f hh
  · exact Fraction.FormB55.checked budget ht f s hh hd
  · exact squareFactor (p:=2) (b:=56) (by decide) (by decide) ht f hh
  · exact Fraction.FormB57.checked budget ht f s hh hd
  · exact Fraction.FormB58.checked budget ht f s hh hd
  · exact Fraction.FormB59.checked budget ht f s hh hd
  · exact squareFactor (p:=2) (b:=60) (by decide) (by decide) ht f hh
  · exact Fraction.FormB61.checked budget ht f s hh hd
  · exact Fraction.FormB62.checked budget ht f s hh hd
  · exact squareFactor (p:=3) (b:=63) (by decide) (by decide) ht f hh
end Erdos364.Finite
#print axioms Erdos364.Finite.forms32
