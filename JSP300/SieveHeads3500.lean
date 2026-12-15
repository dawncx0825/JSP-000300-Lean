import JSP300.SieveHeads3500Part
import JSP300.SieveHeads3550Part

namespace Erdos364.Sieve.Approx.Band.Heads3500

theorem checked {b : ℕ} (hl : 3500 ≤ b) (hu : b < 3600) (hs : Squarefree b) :
    GenericHead b (threshold b) := by
  intro n a c d ht ha hc hh hd
  rcases lt_or_ge b 3550 with h | h
  · exact Heads3500Part.checked hl h hs ht ha hc hh hd
  · exact Heads3550Part.checked h hu hs ht ha hc hh hd

#print axioms checked
end Erdos364.Sieve.Approx.Band.Heads3500
