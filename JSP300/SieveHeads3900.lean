import JSP300.SieveHeads3900Part
import JSP300.SieveHeads3950Part

namespace Erdos364.Sieve.Approx.Band.Heads3900

theorem checked {b : ℕ} (hl : 3900 ≤ b) (hu : b < 4000) (hs : Squarefree b) :
    GenericHead b (threshold b) := by
  intro n a c d ht ha hc hh hd
  rcases lt_or_ge b 3950 with h | h
  · exact Heads3900Part.checked hl h hs ht ha hc hh hd
  · exact Heads3950Part.checked h hu hs ht ha hc hh hd

#print axioms checked
end Erdos364.Sieve.Approx.Band.Heads3900
