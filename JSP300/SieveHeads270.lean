import JSP300.SieveHeads270Part
import JSP300.SieveHeads280Part
import JSP300.SieveHeads290Part

namespace Erdos364.Sieve.Approx.Band.Heads270

theorem checked {b : ℕ} (hl : 270 ≤ b) (hu : b < 300) (hs : Squarefree b) :
    GenericHead b (threshold b) := by
  intro n a c d ht ha hc hh hd
  rcases lt_or_ge b 280 with h | h
  · exact Heads270Part.checked hl h hs ht ha hc hh hd
  rcases lt_or_ge b 290 with h' | h'
  · exact Heads280Part.checked h h' hs ht ha hc hh hd
  · exact Heads290Part.checked h' hu hs ht ha hc hh hd

#print axioms checked
end Erdos364.Sieve.Approx.Band.Heads270
