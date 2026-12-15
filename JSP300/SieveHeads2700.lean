import JSP300.SieveHeads2700Part
import JSP300.SieveHeads2725Part
import JSP300.SieveHeads2750Part
import JSP300.SieveHeads2775Part

namespace Erdos364.Sieve.Approx.Band.Heads2700

theorem checked {b : ℕ} (hl : 2700 ≤ b) (hu : b < 2800) (hs : Squarefree b) :
    GenericHead b (threshold b) := by
  intro n a c d ht ha hc hh hd
  rcases lt_or_ge b 2725 with h | h
  · exact Heads2700Part.checked hl h hs ht ha hc hh hd
  rcases lt_or_ge b 2750 with h' | h'
  · exact Heads2725Part.checked h h' hs ht ha hc hh hd
  rcases lt_or_ge b 2775 with h'' | h''
  · exact Heads2750Part.checked h' h'' hs ht ha hc hh hd
  · exact Heads2775Part.checked h'' hu hs ht ha hc hh hd

#print axioms checked
end Erdos364.Sieve.Approx.Band.Heads2700
