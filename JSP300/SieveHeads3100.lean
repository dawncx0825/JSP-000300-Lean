import JSP300.SieveHeads3100Part
import JSP300.SieveHeads3150Part

namespace Erdos364.Sieve.Approx.Band.Heads3100

theorem checked {b : ℕ} (hl : 3100 ≤ b) (hu : b < 3200) (hs : Squarefree b) :
    GenericHead b (threshold b) := by
  intro n a c d ht ha hc hh hd
  rcases lt_or_ge b 3150 with h | h
  · exact Heads3100Part.checked hl h hs ht ha hc hh hd
  · exact Heads3150Part.checked h hu hs ht ha hc hh hd

#print axioms checked
end Erdos364.Sieve.Approx.Band.Heads3100
