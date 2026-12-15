import JSP300.SieveHeads600Part
import JSP300.SieveHeads620Part
import JSP300.SieveHeads640Part
import JSP300.SieveHeads660Part
import JSP300.SieveHeads680Part

namespace Erdos364.Sieve.Approx.Band.Heads600

theorem checked {b : ℕ} (hl : 600 ≤ b) (hu : b < 700) (hs : Squarefree b) :
    GenericHead b (threshold b) := by
  intro n a c d ht ha hc hh hd
  rcases lt_or_ge b 620 with h | h
  · exact Heads600Part.checked hl h hs ht ha hc hh hd
  rcases lt_or_ge b 640 with h' | h'
  · exact Heads620Part.checked h h' hs ht ha hc hh hd
  rcases lt_or_ge b 660 with h'' | h''
  · exact Heads640Part.checked h' h'' hs ht ha hc hh hd
  rcases lt_or_ge b 680 with h''' | h'''
  · exact Heads660Part.checked h'' h''' hs ht ha hc hh hd
  · exact Heads680Part.checked h''' hu hs ht ha hc hh hd

#print axioms checked
end Erdos364.Sieve.Approx.Band.Heads600
