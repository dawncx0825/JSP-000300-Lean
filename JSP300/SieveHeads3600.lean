import JSP300.SieveHeads3600Part
import JSP300.SieveHeads3650Part

namespace Erdos364.Sieve.Approx.Band.Heads3600

theorem checked {b : ℕ} (hl : 3600 ≤ b) (hu : b < 3700) (hs : Squarefree b) :
    GenericHead b (threshold b) := by
  intro n a c d ht ha hc hh hd
  rcases lt_or_ge b 3650 with h | h
  · exact Heads3600Part.checked hl h hs ht ha hc hh hd
  · exact Heads3650Part.checked h hu hs ht ha hc hh hd

#print axioms checked
end Erdos364.Sieve.Approx.Band.Heads3600
