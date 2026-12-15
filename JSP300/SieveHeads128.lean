import JSP300.SieveHeads128Part
import JSP300.SieveHeads134Part
import JSP300.SieveHeads140Part
import JSP300.SieveHeads146Part
import JSP300.SieveHeads152Part
import JSP300.SieveHeads158Part
import JSP300.SieveHeads164Part
import JSP300.SieveHeads170Part
import JSP300.SieveHeads176Part
import JSP300.SieveHeads182Part
import JSP300.SieveHeads188Part
import JSP300.SieveHeads194Part
import JSP300.SieveHeads200Part
import JSP300.SieveHeads206Part
import JSP300.SieveHeads212Part
import JSP300.SieveHeads218Part
import JSP300.SieveHeads224Part
import JSP300.SieveHeads230Part
import JSP300.SieveHeads236Part
import JSP300.SieveHeads242Part
import JSP300.SieveHeads248Part
import JSP300.SieveHeads254Part

namespace Erdos364.Sieve.Approx.Band.Heads128

theorem checked {b : ℕ} (hl : 128 ≤ b) (hu : b < 257) (hs : Squarefree b) :
    GenericHead b (threshold b) := by
  intro n a c d ht ha hc hh hd
  rcases lt_or_ge b 134 with h | h
  · exact Heads128Part.checked hl h hs ht ha hc hh hd
  rcases lt_or_ge b 140 with h' | h'
  · exact Heads134Part.checked h h' hs ht ha hc hh hd
  rcases lt_or_ge b 146 with h'' | h''
  · exact Heads140Part.checked h' h'' hs ht ha hc hh hd
  rcases lt_or_ge b 152 with h''' | h'''
  · exact Heads146Part.checked h'' h''' hs ht ha hc hh hd
  rcases lt_or_ge b 158 with h'''' | h''''
  · exact Heads152Part.checked h''' h'''' hs ht ha hc hh hd
  rcases lt_or_ge b 164 with h''''' | h'''''
  · exact Heads158Part.checked h'''' h''''' hs ht ha hc hh hd
  rcases lt_or_ge b 170 with h'''''' | h''''''
  · exact Heads164Part.checked h''''' h'''''' hs ht ha hc hh hd
  rcases lt_or_ge b 176 with h''''''' | h'''''''
  · exact Heads170Part.checked h'''''' h''''''' hs ht ha hc hh hd
  rcases lt_or_ge b 182 with h'''''''' | h''''''''
  · exact Heads176Part.checked h''''''' h'''''''' hs ht ha hc hh hd
  rcases lt_or_ge b 188 with h''''''''' | h'''''''''
  · exact Heads182Part.checked h'''''''' h''''''''' hs ht ha hc hh hd
  rcases lt_or_ge b 194 with h'''''''''' | h''''''''''
  · exact Heads188Part.checked h''''''''' h'''''''''' hs ht ha hc hh hd
  rcases lt_or_ge b 200 with h''''''''''' | h'''''''''''
  · exact Heads194Part.checked h'''''''''' h''''''''''' hs ht ha hc hh hd
  rcases lt_or_ge b 206 with h'''''''''''' | h''''''''''''
  · exact Heads200Part.checked h''''''''''' h'''''''''''' hs ht ha hc hh hd
  rcases lt_or_ge b 212 with h''''''''''''' | h'''''''''''''
  · exact Heads206Part.checked h'''''''''''' h''''''''''''' hs ht ha hc hh hd
  rcases lt_or_ge b 218 with h'''''''''''''' | h''''''''''''''
  · exact Heads212Part.checked h''''''''''''' h'''''''''''''' hs ht ha hc hh hd
  rcases lt_or_ge b 224 with h''''''''''''''' | h'''''''''''''''
  · exact Heads218Part.checked h'''''''''''''' h''''''''''''''' hs ht ha hc hh hd
  rcases lt_or_ge b 230 with h'''''''''''''''' | h''''''''''''''''
  · exact Heads224Part.checked h''''''''''''''' h'''''''''''''''' hs ht ha hc hh hd
  rcases lt_or_ge b 236 with h''''''''''''''''' | h'''''''''''''''''
  · exact Heads230Part.checked h'''''''''''''''' h''''''''''''''''' hs ht ha hc hh hd
  rcases lt_or_ge b 242 with h'''''''''''''''''' | h''''''''''''''''''
  · exact Heads236Part.checked h''''''''''''''''' h'''''''''''''''''' hs ht ha hc hh hd
  rcases lt_or_ge b 248 with h''''''''''''''''''' | h'''''''''''''''''''
  · exact Heads242Part.checked h'''''''''''''''''' h''''''''''''''''''' hs ht ha hc hh hd
  rcases lt_or_ge b 254 with h'''''''''''''''''''' | h''''''''''''''''''''
  · exact Heads248Part.checked h''''''''''''''''''' h'''''''''''''''''''' hs ht ha hc hh hd
  · exact Heads254Part.checked h'''''''''''''''''''' hu hs ht ha hc hh hd

#print axioms checked
end Erdos364.Sieve.Approx.Band.Heads128
