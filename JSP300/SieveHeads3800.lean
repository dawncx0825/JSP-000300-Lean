import JSP300.SieveHeads3800Part
import JSP300.SieveHeads3850Part

namespace Erdos364.Sieve.Approx.Band.Heads3800

theorem checked {b : ℕ} (hl : 3800 ≤ b) (hu : b < 3900) (hs : Squarefree b) :
    GenericHead b (threshold b) := by
  intro n a c d ht ha hc hh hd
  rcases lt_or_ge b 3850 with h | h
  · exact Heads3800Part.checked hl h hs ht ha hc hh hd
  · exact Heads3850Part.checked h hu hs ht ha hc hh hd

#print axioms checked
end Erdos364.Sieve.Approx.Band.Heads3800
