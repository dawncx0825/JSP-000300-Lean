import JSP300.SieveHeads1900Part
import JSP300.SieveHeads1925Part
import JSP300.SieveHeads1950Part
import JSP300.SieveHeads1975Part

namespace Erdos364.Sieve.Approx.Band.Heads1900

theorem checked {b : ℕ} (hl : 1900 ≤ b) (hu : b < 2000) (hs : Squarefree b) :
    GenericHead b (threshold b) := by
  intro n a c d ht ha hc hh hd
  rcases lt_or_ge b 1925 with h | h
  · exact Heads1900Part.checked hl h hs ht ha hc hh hd
  rcases lt_or_ge b 1950 with h' | h'
  · exact Heads1925Part.checked h h' hs ht ha hc hh hd
  rcases lt_or_ge b 1975 with h'' | h''
  · exact Heads1950Part.checked h' h'' hs ht ha hc hh hd
  · exact Heads1975Part.checked h'' hu hs ht ha hc hh hd

#print axioms checked
end Erdos364.Sieve.Approx.Band.Heads1900
