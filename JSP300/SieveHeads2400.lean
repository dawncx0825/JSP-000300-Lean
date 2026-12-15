import JSP300.SieveHeads2400Part
import JSP300.SieveHeads2425Part
import JSP300.SieveHeads2450Part
import JSP300.SieveHeads2475Part

namespace Erdos364.Sieve.Approx.Band.Heads2400

theorem checked {b : ℕ} (hl : 2400 ≤ b) (hu : b < 2500) (hs : Squarefree b) :
    GenericHead b (threshold b) := by
  intro n a c d ht ha hc hh hd
  rcases lt_or_ge b 2425 with h | h
  · exact Heads2400Part.checked hl h hs ht ha hc hh hd
  rcases lt_or_ge b 2450 with h' | h'
  · exact Heads2425Part.checked h h' hs ht ha hc hh hd
  rcases lt_or_ge b 2475 with h'' | h''
  · exact Heads2450Part.checked h' h'' hs ht ha hc hh hd
  · exact Heads2475Part.checked h'' hu hs ht ha hc hh hd

#print axioms checked
end Erdos364.Sieve.Approx.Band.Heads2400
