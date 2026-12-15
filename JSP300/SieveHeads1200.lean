import JSP300.SieveHeads1200Part
import JSP300.SieveHeads1220Part
import JSP300.SieveHeads1240Part
import JSP300.SieveHeads1260Part
import JSP300.SieveHeads1280Part

namespace Erdos364.Sieve.Approx.Band.Heads1200

theorem checked {b : ℕ} (hl : 1200 ≤ b) (hu : b < 1300) (hs : Squarefree b) :
    GenericHead b (threshold b) := by
  intro n a c d ht ha hc hh hd
  rcases lt_or_ge b 1220 with h | h
  · exact Heads1200Part.checked hl h hs ht ha hc hh hd
  rcases lt_or_ge b 1240 with h' | h'
  · exact Heads1220Part.checked h h' hs ht ha hc hh hd
  rcases lt_or_ge b 1260 with h'' | h''
  · exact Heads1240Part.checked h' h'' hs ht ha hc hh hd
  rcases lt_or_ge b 1280 with h''' | h'''
  · exact Heads1260Part.checked h'' h''' hs ht ha hc hh hd
  · exact Heads1280Part.checked h''' hu hs ht ha hc hh hd

#print axioms checked
end Erdos364.Sieve.Approx.Band.Heads1200
