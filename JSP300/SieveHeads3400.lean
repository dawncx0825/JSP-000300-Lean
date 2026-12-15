import JSP300.SieveHeads3400Part
import JSP300.SieveHeads3450Part

namespace Erdos364.Sieve.Approx.Band.Heads3400

theorem checked {b : ℕ} (hl : 3400 ≤ b) (hu : b < 3500) (hs : Squarefree b) :
    GenericHead b (threshold b) := by
  intro n a c d ht ha hc hh hd
  rcases lt_or_ge b 3450 with h | h
  · exact Heads3400Part.checked hl h hs ht ha hc hh hd
  · exact Heads3450Part.checked h hu hs ht ha hc hh hd

#print axioms checked
end Erdos364.Sieve.Approx.Band.Heads3400
