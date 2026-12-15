import JSP300.SieveHeads2600Part
import JSP300.SieveHeads2625Part
import JSP300.SieveHeads2650Part
import JSP300.SieveHeads2675Part

namespace Erdos364.Sieve.Approx.Band.Heads2600

theorem checked {b : ℕ} (hl : 2600 ≤ b) (hu : b < 2700) (hs : Squarefree b) :
    GenericHead b (threshold b) := by
  intro n a c d ht ha hc hh hd
  rcases lt_or_ge b 2625 with h | h
  · exact Heads2600Part.checked hl h hs ht ha hc hh hd
  rcases lt_or_ge b 2650 with h' | h'
  · exact Heads2625Part.checked h h' hs ht ha hc hh hd
  rcases lt_or_ge b 2675 with h'' | h''
  · exact Heads2650Part.checked h' h'' hs ht ha hc hh hd
  · exact Heads2675Part.checked h'' hu hs ht ha hc hh hd

#print axioms checked
end Erdos364.Sieve.Approx.Band.Heads2600
