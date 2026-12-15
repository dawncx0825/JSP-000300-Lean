import JSP300.SieveHeads1400Part
import JSP300.SieveHeads1420Part
import JSP300.SieveHeads1440Part
import JSP300.SieveHeads1460Part
import JSP300.SieveHeads1480Part

namespace Erdos364.Sieve.Approx.Band.Heads1400

theorem checked {b : ℕ} (hl : 1400 ≤ b) (hu : b < 1500) (hs : Squarefree b) :
    GenericHead b (threshold b) := by
  intro n a c d ht ha hc hh hd
  rcases lt_or_ge b 1420 with h | h
  · exact Heads1400Part.checked hl h hs ht ha hc hh hd
  rcases lt_or_ge b 1440 with h' | h'
  · exact Heads1420Part.checked h h' hs ht ha hc hh hd
  rcases lt_or_ge b 1460 with h'' | h''
  · exact Heads1440Part.checked h' h'' hs ht ha hc hh hd
  rcases lt_or_ge b 1480 with h''' | h'''
  · exact Heads1460Part.checked h'' h''' hs ht ha hc hh hd
  · exact Heads1480Part.checked h''' hu hs ht ha hc hh hd

#print axioms checked
end Erdos364.Sieve.Approx.Band.Heads1400
