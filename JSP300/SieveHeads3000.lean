import JSP300.SieveHeads3000Part
import JSP300.SieveHeads3050Part

namespace Erdos364.Sieve.Approx.Band.Heads3000

theorem checked {b : ℕ} (hl : 3000 ≤ b) (hu : b < 3100) (hs : Squarefree b) :
    GenericHead b (threshold b) := by
  intro n a c d ht ha hc hh hd
  rcases lt_or_ge b 3050 with h | h
  · exact Heads3000Part.checked hl h hs ht ha hc hh hd
  · exact Heads3050Part.checked h hu hs ht ha hc hh hd

#print axioms checked
end Erdos364.Sieve.Approx.Band.Heads3000
