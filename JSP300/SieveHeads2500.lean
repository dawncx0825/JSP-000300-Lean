import JSP300.SieveHeads2500Part
import JSP300.SieveHeads2525Part
import JSP300.SieveHeads2550Part
import JSP300.SieveHeads2575Part

namespace Erdos364.Sieve.Approx.Band.Heads2500

theorem checked {b : ℕ} (hl : 2500 ≤ b) (hu : b < 2600) (hs : Squarefree b) :
    GenericHead b (threshold b) := by
  intro n a c d ht ha hc hh hd
  rcases lt_or_ge b 2525 with h | h
  · exact Heads2500Part.checked hl h hs ht ha hc hh hd
  rcases lt_or_ge b 2550 with h' | h'
  · exact Heads2525Part.checked h h' hs ht ha hc hh hd
  rcases lt_or_ge b 2575 with h'' | h''
  · exact Heads2550Part.checked h' h'' hs ht ha hc hh hd
  · exact Heads2575Part.checked h'' hu hs ht ha hc hh hd

#print axioms checked
end Erdos364.Sieve.Approx.Band.Heads2500
