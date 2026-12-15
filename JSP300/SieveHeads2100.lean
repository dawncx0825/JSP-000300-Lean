import JSP300.SieveHeads2100Part
import JSP300.SieveHeads2125Part
import JSP300.SieveHeads2150Part
import JSP300.SieveHeads2175Part

namespace Erdos364.Sieve.Approx.Band.Heads2100

theorem checked {b : ℕ} (hl : 2100 ≤ b) (hu : b < 2200) (hs : Squarefree b) :
    GenericHead b (threshold b) := by
  intro n a c d ht ha hc hh hd
  rcases lt_or_ge b 2125 with h | h
  · exact Heads2100Part.checked hl h hs ht ha hc hh hd
  rcases lt_or_ge b 2150 with h' | h'
  · exact Heads2125Part.checked h h' hs ht ha hc hh hd
  rcases lt_or_ge b 2175 with h'' | h''
  · exact Heads2150Part.checked h' h'' hs ht ha hc hh hd
  · exact Heads2175Part.checked h'' hu hs ht ha hc hh hd

#print axioms checked
end Erdos364.Sieve.Approx.Band.Heads2100
