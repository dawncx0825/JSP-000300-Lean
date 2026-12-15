import JSP300.SieveHeads900Part
import JSP300.SieveHeads920Part
import JSP300.SieveHeads940Part
import JSP300.SieveHeads960Part
import JSP300.SieveHeads980Part

namespace Erdos364.Sieve.Approx.Band.Heads900

theorem checked {b : ℕ} (hl : 900 ≤ b) (hu : b < 1000) (hs : Squarefree b) :
    GenericHead b (threshold b) := by
  intro n a c d ht ha hc hh hd
  rcases lt_or_ge b 920 with h | h
  · exact Heads900Part.checked hl h hs ht ha hc hh hd
  rcases lt_or_ge b 940 with h' | h'
  · exact Heads920Part.checked h h' hs ht ha hc hh hd
  rcases lt_or_ge b 960 with h'' | h''
  · exact Heads940Part.checked h' h'' hs ht ha hc hh hd
  rcases lt_or_ge b 980 with h''' | h'''
  · exact Heads960Part.checked h'' h''' hs ht ha hc hh hd
  · exact Heads980Part.checked h''' hu hs ht ha hc hh hd

#print axioms checked
end Erdos364.Sieve.Approx.Band.Heads900
