import JSP300.FormB5
import JSP300.FormB6
import JSP300.FormB7
import JSP300.FormB10
import JSP300.FormB11
import JSP300.FormB13
import JSP300.FormB14
import JSP300.FormB15
import JSP300.FormB17
import JSP300.FormB19
import JSP300.FormB21
import JSP300.FormB22
import JSP300.FormB23
import JSP300.FormB26
import JSP300.FormB29
import JSP300.FormB30
import JSP300.FormB31
import JSP300.Partition
import JSP300.ThreeHeadSmall

namespace Erdos364.Finite
open Sieve.Approx.Band

theorem forms5 (budget : Three.Budget) : Block 5 32 := by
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
  · exact Fraction.FormB10.checked budget ht f s hh hd
  · exact Fraction.FormB11.checked budget ht f s hh hd
  · exact squareFactor (p:=2) (b:=12) (by decide) (by decide) ht f hh
  · exact Fraction.FormB13.checked budget ht f s hh hd
  · exact Fraction.FormB14.checked budget ht f s hh hd
  · exact Fraction.FormB15.checked budget ht f s hh hd
  · exact squareFactor (p:=2) (b:=16) (by decide) (by decide) ht f hh
  · exact Fraction.FormB17.checked budget ht f s hh hd
  · exact squareFactor (p:=3) (b:=18) (by decide) (by decide) ht f hh
  · exact Fraction.FormB19.checked budget ht f s hh hd
  · exact squareFactor (p:=2) (b:=20) (by decide) (by decide) ht f hh
  · exact Fraction.FormB21.checked budget ht f s hh hd
  · exact Fraction.FormB22.checked budget ht f s hh hd
  · exact Fraction.FormB23.checked budget ht f s hh hd
  · exact squareFactor (p:=2) (b:=24) (by decide) (by decide) ht f hh
  · exact squareFactor (p:=5) (b:=25) (by decide) (by decide) ht f hh
  · exact Fraction.FormB26.checked budget ht f s hh hd
  · exact squareFactor (p:=3) (b:=27) (by decide) (by decide) ht f hh
  · exact squareFactor (p:=2) (b:=28) (by decide) (by decide) ht f hh
  · exact Fraction.FormB29.checked budget ht f s hh hd
  · exact Fraction.FormB30.checked budget ht f s hh hd
  · exact Fraction.FormB31.checked budget ht f s hh hd
end Erdos364.Finite
#print axioms Erdos364.Finite.forms5
