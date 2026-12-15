import JSP300.SieveHeads700Part
import JSP300.SieveHeads720Part
import JSP300.SieveHeads740Part
import JSP300.SieveHeads760Part
import JSP300.SieveHeads780Part

namespace Erdos364.Sieve.Approx.Band.Heads700

theorem checked {b : ℕ} (hl : 700 ≤ b) (hu : b < 800) (hs : Squarefree b) :
    GenericHead b (threshold b) := by
  intro n a c d ht ha hc hh hd
  rcases lt_or_ge b 720 with h | h
  · exact Heads700Part.checked hl h hs ht ha hc hh hd
  rcases lt_or_ge b 740 with h' | h'
  · exact Heads720Part.checked h h' hs ht ha hc hh hd
  rcases lt_or_ge b 760 with h'' | h''
  · exact Heads740Part.checked h' h'' hs ht ha hc hh hd
  rcases lt_or_ge b 780 with h''' | h'''
  · exact Heads760Part.checked h'' h''' hs ht ha hc hh hd
  · exact Heads780Part.checked h''' hu hs ht ha hc hh hd

#print axioms checked
end Erdos364.Sieve.Approx.Band.Heads700
