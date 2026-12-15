import JSP300.SieveRun
import JSP300.Sieve

namespace Erdos364.Sieve

theorem cap16 {n a b : ℕ} (frame : Score.FrameEstimate) (h : Triple n) (f : Rep n a b) :
    b < 2^16 := by
  by_contra! hb
  have hu := (cap17 frame h f).1
  obtain ⟨w,hw,hlo,hhi⟩ := bands_cover hb hu
  have hgood := band_eligible frame h f hb hw hlo
  apply grid_sound hw hlo hhi hgood (grids_ok hw)
  rwa [← f.eq]

theorem conditional16 (cmp : Score.Comparison) (all : FilteredCensus (2^16)) :
    ¬ ∃ n : ℕ, Nat.Powerful n ∧ Nat.Powerful (n+1) ∧ Nat.Powerful (n+2) := by
  intro bad
  obtain ⟨n,h⟩ := centered.mp bad
  have frame := Score.frame_of_interval (Score.interval_of_comparison cmp)
  obtain ⟨a,b,c,d,s⟩ := h.search (Score.height frame)
  have hb := cap16 frame h s.center
  exact exclude all h s hb (by omega)

end Erdos364.Sieve
