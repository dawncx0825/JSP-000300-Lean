import JSP300.Sieve
import JSP300.SieveEdge

namespace Erdos364.Sieve

theorem conditional17 (cmp : Score.Comparison) (all : FilteredCensus (2^17)) :
    ¬ ∃ n : ℕ, Nat.Powerful n ∧ Nat.Powerful (n+1) ∧ Nat.Powerful (n+2) := by
  intro bad
  obtain ⟨n,h⟩ := centered.mp bad
  have frame := Score.frame_of_interval (Score.interval_of_comparison cmp)
  obtain ⟨a,b,c,d,s⟩ := h.search (Score.height frame)
  obtain ⟨hb,h3⟩ := cap17 frame h s.center
  exact exclude all h s hb h3

end Erdos364.Sieve
