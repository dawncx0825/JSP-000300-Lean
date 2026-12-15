import JSP300.SieveHeads1300Part
import JSP300.SieveHeads1320Part
import JSP300.SieveHeads1340Part
import JSP300.SieveHeads1360Part
import JSP300.SieveHeads1380Part

namespace Erdos364.Sieve.Approx.Band.Heads1300

theorem checked {b : ℕ} (hl : 1300 ≤ b) (hu : b < 1400) (hs : Squarefree b) :
    GenericHead b (threshold b) := by
  intro n a c d ht ha hc hh hd
  rcases lt_or_ge b 1320 with h | h
  · exact Heads1300Part.checked hl h hs ht ha hc hh hd
  rcases lt_or_ge b 1340 with h' | h'
  · exact Heads1320Part.checked h h' hs ht ha hc hh hd
  rcases lt_or_ge b 1360 with h'' | h''
  · exact Heads1340Part.checked h' h'' hs ht ha hc hh hd
  rcases lt_or_ge b 1380 with h''' | h'''
  · exact Heads1360Part.checked h'' h''' hs ht ha hc hh hd
  · exact Heads1380Part.checked h''' hu hs ht ha hc hh hd

#print axioms checked
end Erdos364.Sieve.Approx.Band.Heads1300
