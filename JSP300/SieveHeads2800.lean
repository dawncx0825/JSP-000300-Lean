import JSP300.SieveHeads2800Part
import JSP300.SieveHeads2825Part
import JSP300.SieveHeads2850Part
import JSP300.SieveHeads2875Part

namespace Erdos364.Sieve.Approx.Band.Heads2800

theorem checked {b : ℕ} (hl : 2800 ≤ b) (hu : b < 2900) (hs : Squarefree b) :
    GenericHead b (threshold b) := by
  intro n a c d ht ha hc hh hd
  rcases lt_or_ge b 2825 with h | h
  · exact Heads2800Part.checked hl h hs ht ha hc hh hd
  rcases lt_or_ge b 2850 with h' | h'
  · exact Heads2825Part.checked h h' hs ht ha hc hh hd
  rcases lt_or_ge b 2875 with h'' | h''
  · exact Heads2850Part.checked h' h'' hs ht ha hc hh hd
  · exact Heads2875Part.checked h'' hu hs ht ha hc hh hd

#print axioms checked
end Erdos364.Sieve.Approx.Band.Heads2800
