import JSP300.SieveHeads2900Part
import JSP300.SieveHeads2925Part
import JSP300.SieveHeads2950Part
import JSP300.SieveHeads2975Part

namespace Erdos364.Sieve.Approx.Band.Heads2900

theorem checked {b : ℕ} (hl : 2900 ≤ b) (hu : b < 3000) (hs : Squarefree b) :
    GenericHead b (threshold b) := by
  intro n a c d ht ha hc hh hd
  rcases lt_or_ge b 2925 with h | h
  · exact Heads2900Part.checked hl h hs ht ha hc hh hd
  rcases lt_or_ge b 2950 with h' | h'
  · exact Heads2925Part.checked h h' hs ht ha hc hh hd
  rcases lt_or_ge b 2975 with h'' | h''
  · exact Heads2950Part.checked h' h'' hs ht ha hc hh hd
  · exact Heads2975Part.checked h'' hu hs ht ha hc hh hd

#print axioms checked
end Erdos364.Sieve.Approx.Band.Heads2900
