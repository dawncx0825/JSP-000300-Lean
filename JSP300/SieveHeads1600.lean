import JSP300.SieveHeads1600Part
import JSP300.SieveHeads1620Part
import JSP300.SieveHeads1640Part
import JSP300.SieveHeads1660Part
import JSP300.SieveHeads1680Part

namespace Erdos364.Sieve.Approx.Band.Heads1600

theorem checked {b : ℕ} (hl : 1600 ≤ b) (hu : b < 1700) (hs : Squarefree b) :
    GenericHead b (threshold b) := by
  intro n a c d ht ha hc hh hd
  rcases lt_or_ge b 1620 with h | h
  · exact Heads1600Part.checked hl h hs ht ha hc hh hd
  rcases lt_or_ge b 1640 with h' | h'
  · exact Heads1620Part.checked h h' hs ht ha hc hh hd
  rcases lt_or_ge b 1660 with h'' | h''
  · exact Heads1640Part.checked h' h'' hs ht ha hc hh hd
  rcases lt_or_ge b 1680 with h''' | h'''
  · exact Heads1660Part.checked h'' h''' hs ht ha hc hh hd
  · exact Heads1680Part.checked h''' hu hs ht ha hc hh hd

#print axioms checked
end Erdos364.Sieve.Approx.Band.Heads1600
