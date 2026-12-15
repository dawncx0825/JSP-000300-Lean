import JSP300.SieveHeads3300Part
import JSP300.SieveHeads3350Part

namespace Erdos364.Sieve.Approx.Band.Heads3300

theorem checked {b : ℕ} (hl : 3300 ≤ b) (hu : b < 3400) (hs : Squarefree b) :
    GenericHead b (threshold b) := by
  intro n a c d ht ha hc hh hd
  rcases lt_or_ge b 3350 with h | h
  · exact Heads3300Part.checked hl h hs ht ha hc hh hd
  · exact Heads3350Part.checked h hu hs ht ha hc hh hd

#print axioms checked
end Erdos364.Sieve.Approx.Band.Heads3300
