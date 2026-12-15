import JSP300.SieveHeads1500Part
import JSP300.SieveHeads1520Part
import JSP300.SieveHeads1540Part
import JSP300.SieveHeads1560Part
import JSP300.SieveHeads1580Part

namespace Erdos364.Sieve.Approx.Band.Heads1500

theorem checked {b : ℕ} (hl : 1500 ≤ b) (hu : b < 1600) (hs : Squarefree b) :
    GenericHead b (threshold b) := by
  intro n a c d ht ha hc hh hd
  rcases lt_or_ge b 1520 with h | h
  · exact Heads1500Part.checked hl h hs ht ha hc hh hd
  rcases lt_or_ge b 1540 with h' | h'
  · exact Heads1520Part.checked h h' hs ht ha hc hh hd
  rcases lt_or_ge b 1560 with h'' | h''
  · exact Heads1540Part.checked h' h'' hs ht ha hc hh hd
  rcases lt_or_ge b 1580 with h''' | h'''
  · exact Heads1560Part.checked h'' h''' hs ht ha hc hh hd
  · exact Heads1580Part.checked h''' hu hs ht ha hc hh hd

#print axioms checked
end Erdos364.Sieve.Approx.Band.Heads1500
