import JSP300.SieveHeads2300Part
import JSP300.SieveHeads2325Part
import JSP300.SieveHeads2350Part
import JSP300.SieveHeads2375Part

namespace Erdos364.Sieve.Approx.Band.Heads2300

theorem checked {b : ℕ} (hl : 2300 ≤ b) (hu : b < 2400) (hs : Squarefree b) :
    GenericHead b (threshold b) := by
  intro n a c d ht ha hc hh hd
  rcases lt_or_ge b 2325 with h | h
  · exact Heads2300Part.checked hl h hs ht ha hc hh hd
  rcases lt_or_ge b 2350 with h' | h'
  · exact Heads2325Part.checked h h' hs ht ha hc hh hd
  rcases lt_or_ge b 2375 with h'' | h''
  · exact Heads2350Part.checked h' h'' hs ht ha hc hh hd
  · exact Heads2375Part.checked h'' hu hs ht ha hc hh hd

#print axioms checked
end Erdos364.Sieve.Approx.Band.Heads2300
