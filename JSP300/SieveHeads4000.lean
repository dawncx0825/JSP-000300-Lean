import JSP300.SieveHeads4000Part
import JSP300.SieveHeads4050Part

namespace Erdos364.Sieve.Approx.Band.Heads4000

theorem checked {b : ℕ} (hl : 4000 ≤ b) (hu : b < 4096) (hs : Squarefree b) :
    GenericHead b (threshold b) := by
  intro n a c d ht ha hc hh hd
  rcases lt_or_ge b 4050 with h | h
  · exact Heads4000Part.checked hl h hs ht ha hc hh hd
  · exact Heads4050Part.checked h hu hs ht ha hc hh hd

#print axioms checked
end Erdos364.Sieve.Approx.Band.Heads4000
