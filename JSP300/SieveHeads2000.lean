import JSP300.SieveHeads2000Part
import JSP300.SieveHeads2025Part
import JSP300.SieveHeads2050Part
import JSP300.SieveHeads2075Part

namespace Erdos364.Sieve.Approx.Band.Heads2000

theorem checked {b : ℕ} (hl : 2000 ≤ b) (hu : b < 2100) (hs : Squarefree b) :
    GenericHead b (threshold b) := by
  intro n a c d ht ha hc hh hd
  rcases lt_or_ge b 2025 with h | h
  · exact Heads2000Part.checked hl h hs ht ha hc hh hd
  rcases lt_or_ge b 2050 with h' | h'
  · exact Heads2025Part.checked h h' hs ht ha hc hh hd
  rcases lt_or_ge b 2075 with h'' | h''
  · exact Heads2050Part.checked h' h'' hs ht ha hc hh hd
  · exact Heads2075Part.checked h'' hu hs ht ha hc hh hd

#print axioms checked
end Erdos364.Sieve.Approx.Band.Heads2000
