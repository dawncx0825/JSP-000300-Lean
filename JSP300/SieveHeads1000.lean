import JSP300.SieveHeads1000Part
import JSP300.SieveHeads1020Part
import JSP300.SieveHeads1040Part
import JSP300.SieveHeads1060Part
import JSP300.SieveHeads1080Part

namespace Erdos364.Sieve.Approx.Band.Heads1000

theorem checked {b : ℕ} (hl : 1000 ≤ b) (hu : b < 1100) (hs : Squarefree b) :
    GenericHead b (threshold b) := by
  intro n a c d ht ha hc hh hd
  rcases lt_or_ge b 1020 with h | h
  · exact Heads1000Part.checked hl h hs ht ha hc hh hd
  rcases lt_or_ge b 1040 with h' | h'
  · exact Heads1020Part.checked h h' hs ht ha hc hh hd
  rcases lt_or_ge b 1060 with h'' | h''
  · exact Heads1040Part.checked h' h'' hs ht ha hc hh hd
  rcases lt_or_ge b 1080 with h''' | h'''
  · exact Heads1060Part.checked h'' h''' hs ht ha hc hh hd
  · exact Heads1080Part.checked h''' hu hs ht ha hc hh hd

#print axioms checked
end Erdos364.Sieve.Approx.Band.Heads1000
