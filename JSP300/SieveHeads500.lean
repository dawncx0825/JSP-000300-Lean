import JSP300.SieveHeads500Part
import JSP300.SieveHeads510Part
import JSP300.SieveHeads520Part
import JSP300.SieveHeads530Part
import JSP300.SieveHeads540Part
import JSP300.SieveHeads550Part
import JSP300.SieveHeads560Part
import JSP300.SieveHeads570Part
import JSP300.SieveHeads580Part
import JSP300.SieveHeads590Part

namespace Erdos364.Sieve.Approx.Band.Heads500

theorem checked {b : ℕ} (hl : 500 ≤ b) (hu : b < 600) (hs : Squarefree b) :
    GenericHead b (threshold b) := by
  intro n a c d ht ha hc hh hd
  rcases lt_or_ge b 510 with h | h
  · exact Heads500Part.checked hl h hs ht ha hc hh hd
  rcases lt_or_ge b 520 with h' | h'
  · exact Heads510Part.checked h h' hs ht ha hc hh hd
  rcases lt_or_ge b 530 with h'' | h''
  · exact Heads520Part.checked h' h'' hs ht ha hc hh hd
  rcases lt_or_ge b 540 with h''' | h'''
  · exact Heads530Part.checked h'' h''' hs ht ha hc hh hd
  rcases lt_or_ge b 550 with h'''' | h''''
  · exact Heads540Part.checked h''' h'''' hs ht ha hc hh hd
  rcases lt_or_ge b 560 with h''''' | h'''''
  · exact Heads550Part.checked h'''' h''''' hs ht ha hc hh hd
  rcases lt_or_ge b 570 with h'''''' | h''''''
  · exact Heads560Part.checked h''''' h'''''' hs ht ha hc hh hd
  rcases lt_or_ge b 580 with h''''''' | h'''''''
  · exact Heads570Part.checked h'''''' h''''''' hs ht ha hc hh hd
  rcases lt_or_ge b 590 with h'''''''' | h''''''''
  · exact Heads580Part.checked h''''''' h'''''''' hs ht ha hc hh hd
  · exact Heads590Part.checked h'''''''' hu hs ht ha hc hh hd

#print axioms checked
end Erdos364.Sieve.Approx.Band.Heads500
