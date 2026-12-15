import JSP300.SieveHeads64Part
import JSP300.SieveHeads68Part
import JSP300.SieveHeads72Part
import JSP300.SieveHeads76Part
import JSP300.SieveHeads80Part
import JSP300.SieveHeads84Part
import JSP300.SieveHeads88Part
import JSP300.SieveHeads92Part
import JSP300.SieveHeads96Part
import JSP300.SieveHeads100Part
import JSP300.SieveHeads104Part
import JSP300.SieveHeads108Part
import JSP300.SieveHeads112Part
import JSP300.SieveHeads116Part
import JSP300.SieveHeads120Part
import JSP300.SieveHeads124Part

namespace Erdos364.Sieve.Approx.Band.Heads64

theorem checked {b : ℕ} (hl : 64 ≤ b) (hu : b < 128) (hs : Squarefree b) :
    GenericHead b (threshold b) := by
  intro n a c d ht ha hc hh hd
  rcases lt_or_ge b 68 with h | h
  · exact Heads64Part.checked hl h hs ht ha hc hh hd
  rcases lt_or_ge b 72 with h' | h'
  · exact Heads68Part.checked h h' hs ht ha hc hh hd
  rcases lt_or_ge b 76 with h'' | h''
  · exact Heads72Part.checked h' h'' hs ht ha hc hh hd
  rcases lt_or_ge b 80 with h''' | h'''
  · exact Heads76Part.checked h'' h''' hs ht ha hc hh hd
  rcases lt_or_ge b 84 with h'''' | h''''
  · exact Heads80Part.checked h''' h'''' hs ht ha hc hh hd
  rcases lt_or_ge b 88 with h''''' | h'''''
  · exact Heads84Part.checked h'''' h''''' hs ht ha hc hh hd
  rcases lt_or_ge b 92 with h'''''' | h''''''
  · exact Heads88Part.checked h''''' h'''''' hs ht ha hc hh hd
  rcases lt_or_ge b 96 with h''''''' | h'''''''
  · exact Heads92Part.checked h'''''' h''''''' hs ht ha hc hh hd
  rcases lt_or_ge b 100 with h'''''''' | h''''''''
  · exact Heads96Part.checked h''''''' h'''''''' hs ht ha hc hh hd
  rcases lt_or_ge b 104 with h''''''''' | h'''''''''
  · exact Heads100Part.checked h'''''''' h''''''''' hs ht ha hc hh hd
  rcases lt_or_ge b 108 with h'''''''''' | h''''''''''
  · exact Heads104Part.checked h''''''''' h'''''''''' hs ht ha hc hh hd
  rcases lt_or_ge b 112 with h''''''''''' | h'''''''''''
  · exact Heads108Part.checked h'''''''''' h''''''''''' hs ht ha hc hh hd
  rcases lt_or_ge b 116 with h'''''''''''' | h''''''''''''
  · exact Heads112Part.checked h''''''''''' h'''''''''''' hs ht ha hc hh hd
  rcases lt_or_ge b 120 with h''''''''''''' | h'''''''''''''
  · exact Heads116Part.checked h'''''''''''' h''''''''''''' hs ht ha hc hh hd
  rcases lt_or_ge b 124 with h'''''''''''''' | h''''''''''''''
  · exact Heads120Part.checked h''''''''''''' h'''''''''''''' hs ht ha hc hh hd
  · exact Heads124Part.checked h'''''''''''''' hu hs ht ha hc hh hd

#print axioms checked
end Erdos364.Sieve.Approx.Band.Heads64
