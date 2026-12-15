import JSP300.SieveHeads2200Part
import JSP300.SieveHeads2225Part
import JSP300.SieveHeads2250Part
import JSP300.SieveHeads2275Part

namespace Erdos364.Sieve.Approx.Band.Heads2200

theorem checked {b : ℕ} (hl : 2200 ≤ b) (hu : b < 2300) (hs : Squarefree b) :
    GenericHead b (threshold b) := by
  intro n a c d ht ha hc hh hd
  rcases lt_or_ge b 2225 with h | h
  · exact Heads2200Part.checked hl h hs ht ha hc hh hd
  rcases lt_or_ge b 2250 with h' | h'
  · exact Heads2225Part.checked h h' hs ht ha hc hh hd
  rcases lt_or_ge b 2275 with h'' | h''
  · exact Heads2250Part.checked h' h'' hs ht ha hc hh hd
  · exact Heads2275Part.checked h'' hu hs ht ha hc hh hd

#print axioms checked
end Erdos364.Sieve.Approx.Band.Heads2200
