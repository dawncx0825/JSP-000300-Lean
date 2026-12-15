import JSP300.SieveHeads300Part
import JSP300.SieveHeads310Part
import JSP300.SieveHeads320Part
import JSP300.SieveHeads330Part
import JSP300.SieveHeads340Part
import JSP300.SieveHeads350Part
import JSP300.SieveHeads360Part
import JSP300.SieveHeads370Part
import JSP300.SieveHeads380Part
import JSP300.SieveHeads390Part

namespace Erdos364.Sieve.Approx.Band.Heads300

theorem checked {b : ℕ} (hl : 300 ≤ b) (hu : b < 400) (hs : Squarefree b) :
    GenericHead b (threshold b) := by
  intro n a c d ht ha hc hh hd
  rcases lt_or_ge b 310 with h | h
  · exact Heads300Part.checked hl h hs ht ha hc hh hd
  rcases lt_or_ge b 320 with h' | h'
  · exact Heads310Part.checked h h' hs ht ha hc hh hd
  rcases lt_or_ge b 330 with h'' | h''
  · exact Heads320Part.checked h' h'' hs ht ha hc hh hd
  rcases lt_or_ge b 340 with h''' | h'''
  · exact Heads330Part.checked h'' h''' hs ht ha hc hh hd
  rcases lt_or_ge b 350 with h'''' | h''''
  · exact Heads340Part.checked h''' h'''' hs ht ha hc hh hd
  rcases lt_or_ge b 360 with h''''' | h'''''
  · exact Heads350Part.checked h'''' h''''' hs ht ha hc hh hd
  rcases lt_or_ge b 370 with h'''''' | h''''''
  · exact Heads360Part.checked h''''' h'''''' hs ht ha hc hh hd
  rcases lt_or_ge b 380 with h''''''' | h'''''''
  · exact Heads370Part.checked h'''''' h''''''' hs ht ha hc hh hd
  rcases lt_or_ge b 390 with h'''''''' | h''''''''
  · exact Heads380Part.checked h''''''' h'''''''' hs ht ha hc hh hd
  · exact Heads390Part.checked h'''''''' hu hs ht ha hc hh hd

#print axioms checked
end Erdos364.Sieve.Approx.Band.Heads300
