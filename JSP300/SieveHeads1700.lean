import JSP300.SieveHeads1700Part
import JSP300.SieveHeads1720Part
import JSP300.SieveHeads1740Part
import JSP300.SieveHeads1760Part
import JSP300.SieveHeads1780Part

namespace Erdos364.Sieve.Approx.Band.Heads1700

theorem checked {b : ℕ} (hl : 1700 ≤ b) (hu : b < 1800) (hs : Squarefree b) :
    GenericHead b (threshold b) := by
  intro n a c d ht ha hc hh hd
  rcases lt_or_ge b 1720 with h | h
  · exact Heads1700Part.checked hl h hs ht ha hc hh hd
  rcases lt_or_ge b 1740 with h' | h'
  · exact Heads1720Part.checked h h' hs ht ha hc hh hd
  rcases lt_or_ge b 1760 with h'' | h''
  · exact Heads1740Part.checked h' h'' hs ht ha hc hh hd
  rcases lt_or_ge b 1780 with h''' | h'''
  · exact Heads1760Part.checked h'' h''' hs ht ha hc hh hd
  · exact Heads1780Part.checked h''' hu hs ht ha hc hh hd

#print axioms checked
end Erdos364.Sieve.Approx.Band.Heads1700
