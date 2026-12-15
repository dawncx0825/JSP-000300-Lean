import JSP300.SieveHeads3200Part
import JSP300.SieveHeads3250Part

namespace Erdos364.Sieve.Approx.Band.Heads3200

theorem checked {b : ℕ} (hl : 3200 ≤ b) (hu : b < 3300) (hs : Squarefree b) :
    GenericHead b (threshold b) := by
  intro n a c d ht ha hc hh hd
  rcases lt_or_ge b 3250 with h | h
  · exact Heads3200Part.checked hl h hs ht ha hc hh hd
  · exact Heads3250Part.checked h hu hs ht ha hc hh hd

#print axioms checked
end Erdos364.Sieve.Approx.Band.Heads3200
