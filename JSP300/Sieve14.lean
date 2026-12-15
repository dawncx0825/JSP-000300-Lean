import JSP300.Sieve14Fine
import JSP300.Sieve14Run9
import JSP300.SieveSquareBridge

namespace Erdos364.Sieve

theorem Mid.grids_ok : Mid.Grids := by
  intro w hw
  simp only [Mid.slices,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Mid.runs0
  · exact Mid.runs1
  · exact Mid.runs2
  · exact Mid.runs3
  · exact Mid.runs4
  · exact Mid.runs5
  · exact Mid.runs6
  · exact Mid.runs7
  · exact Mid.runs8
  · exact Mid.runs9

theorem cap14 {n a b : ℕ} (budget14 : Budget14) (frame : Score.FrameEstimate)
    (h : Triple n) (f : Rep n a b) : b < 2^14 :=
  cap14_of_grids budget14 Mid.grids_ok frame h f

theorem conditional14 (cmp : Score.Comparison) (budget14 : Budget14) (all : FineCensus (2^14)) :
    ¬ ∃ n : ℕ, Nat.Powerful n ∧ Nat.Powerful (n+1) ∧ Nat.Powerful (n+2) :=
  conditional14_of_grids cmp budget14 Mid.grids_ok all

theorem Mid.conditional14 (cmp : Score.Comparison) (budget14 : Budget14)
    (all : Mid.FineCensus (2^14)) :
    ¬ ∃ n : ℕ, Nat.Powerful n ∧ Nat.Powerful (n+1) ∧ Nat.Powerful (n+2) :=
  Mid.conditional_of_grids cmp budget14 Mid.grids_ok all

theorem Square.conditional14 (cmp : Score.Comparison) (budget14 : Budget14)
    (sq : Square.NoSquare) (other : Square.Others (2^14)) :
    ¬ ∃ n : ℕ, Nat.Powerful n ∧ Nat.Powerful (n+1) ∧ Nat.Powerful (n+2) := by
  apply Square.conditional cmp sq
  intro n a b ht f hb _
  exact other n a b ht f hb (cap14 budget14
    (Score.frame_of_interval (Score.interval_of_comparison cmp)) ht f)

end Erdos364.Sieve
