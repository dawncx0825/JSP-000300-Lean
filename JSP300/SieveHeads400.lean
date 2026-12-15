import JSP300.SieveHeads400Part
import JSP300.SieveHeads410Part
import JSP300.SieveHeads420Part
import JSP300.SieveHeads430Part
import JSP300.SieveHeads440Part
import JSP300.SieveHeads450Part
import JSP300.SieveHeads460Part
import JSP300.SieveHeads470Part
import JSP300.SieveHeads480Part
import JSP300.SieveHeads490Part

namespace Erdos364.Sieve.Approx.Band.Heads400

theorem checked {b : ℕ} (hl : 400 ≤ b) (hu : b < 500) (hs : Squarefree b) :
    GenericHead b (threshold b) := by
  intro n a c d ht ha hc hh hd
  rcases lt_or_ge b 410 with h | h
  · exact Heads400Part.checked hl h hs ht ha hc hh hd
  rcases lt_or_ge b 420 with h' | h'
  · exact Heads410Part.checked h h' hs ht ha hc hh hd
  rcases lt_or_ge b 430 with h'' | h''
  · exact Heads420Part.checked h' h'' hs ht ha hc hh hd
  rcases lt_or_ge b 440 with h''' | h'''
  · exact Heads430Part.checked h'' h''' hs ht ha hc hh hd
  rcases lt_or_ge b 450 with h'''' | h''''
  · exact Heads440Part.checked h''' h'''' hs ht ha hc hh hd
  rcases lt_or_ge b 460 with h''''' | h'''''
  · exact Heads450Part.checked h'''' h''''' hs ht ha hc hh hd
  rcases lt_or_ge b 470 with h'''''' | h''''''
  · exact Heads460Part.checked h''''' h'''''' hs ht ha hc hh hd
  rcases lt_or_ge b 480 with h''''''' | h'''''''
  · exact Heads470Part.checked h'''''' h''''''' hs ht ha hc hh hd
  rcases lt_or_ge b 490 with h'''''''' | h''''''''
  · exact Heads480Part.checked h''''''' h'''''''' hs ht ha hc hh hd
  · exact Heads490Part.checked h'''''''' hu hs ht ha hc hh hd

#print axioms checked
end Erdos364.Sieve.Approx.Band.Heads400
