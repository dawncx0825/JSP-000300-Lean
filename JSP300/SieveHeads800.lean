import JSP300.SieveHeads800Part
import JSP300.SieveHeads820Part
import JSP300.SieveHeads840Part
import JSP300.SieveHeads860Part
import JSP300.SieveHeads880Part

namespace Erdos364.Sieve.Approx.Band.Heads800

theorem checked {b : ℕ} (hl : 800 ≤ b) (hu : b < 900) (hs : Squarefree b) :
    GenericHead b (threshold b) := by
  intro n a c d ht ha hc hh hd
  rcases lt_or_ge b 820 with h | h
  · exact Heads800Part.checked hl h hs ht ha hc hh hd
  rcases lt_or_ge b 840 with h' | h'
  · exact Heads820Part.checked h h' hs ht ha hc hh hd
  rcases lt_or_ge b 860 with h'' | h''
  · exact Heads840Part.checked h' h'' hs ht ha hc hh hd
  rcases lt_or_ge b 880 with h''' | h'''
  · exact Heads860Part.checked h'' h''' hs ht ha hc hh hd
  · exact Heads880Part.checked h''' hu hs ht ha hc hh hd

#print axioms checked
end Erdos364.Sieve.Approx.Band.Heads800
