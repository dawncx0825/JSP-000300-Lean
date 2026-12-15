import JSP300.SieveHeads1800Part
import JSP300.SieveHeads1825Part
import JSP300.SieveHeads1850Part
import JSP300.SieveHeads1875Part

namespace Erdos364.Sieve.Approx.Band.Heads1800

theorem checked {b : ℕ} (hl : 1800 ≤ b) (hu : b < 1900) (hs : Squarefree b) :
    GenericHead b (threshold b) := by
  intro n a c d ht ha hc hh hd
  rcases lt_or_ge b 1825 with h | h
  · exact Heads1800Part.checked hl h hs ht ha hc hh hd
  rcases lt_or_ge b 1850 with h' | h'
  · exact Heads1825Part.checked h h' hs ht ha hc hh hd
  rcases lt_or_ge b 1875 with h'' | h''
  · exact Heads1850Part.checked h' h'' hs ht ha hc hh hd
  · exact Heads1875Part.checked h'' hu hs ht ha hc hh hd

#print axioms checked
end Erdos364.Sieve.Approx.Band.Heads1800
