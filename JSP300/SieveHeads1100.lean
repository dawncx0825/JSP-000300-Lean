import JSP300.SieveHeads1100Part
import JSP300.SieveHeads1120Part
import JSP300.SieveHeads1140Part
import JSP300.SieveHeads1160Part
import JSP300.SieveHeads1180Part

namespace Erdos364.Sieve.Approx.Band.Heads1100

theorem checked {b : ℕ} (hl : 1100 ≤ b) (hu : b < 1200) (hs : Squarefree b) :
    GenericHead b (threshold b) := by
  intro n a c d ht ha hc hh hd
  rcases lt_or_ge b 1120 with h | h
  · exact Heads1100Part.checked hl h hs ht ha hc hh hd
  rcases lt_or_ge b 1140 with h' | h'
  · exact Heads1120Part.checked h h' hs ht ha hc hh hd
  rcases lt_or_ge b 1160 with h'' | h''
  · exact Heads1140Part.checked h' h'' hs ht ha hc hh hd
  rcases lt_or_ge b 1180 with h''' | h'''
  · exact Heads1160Part.checked h'' h''' hs ht ha hc hh hd
  · exact Heads1180Part.checked h''' hu hs ht ha hc hh hd

#print axioms checked
end Erdos364.Sieve.Approx.Band.Heads1100
