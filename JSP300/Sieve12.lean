import JSP300.Sieve12Run15
import JSP300.Sieve12Bridge

namespace Erdos364.Sieve
namespace Twelve

theorem grids_ok : Grids := by
  intro b hl hi
  by_cases h0 : b < 4352
  · exact runs0 b (by omega) h0
  by_cases h1 : b < 4608
  · exact runs1 b (by omega) h1
  by_cases h2 : b < 4864
  · exact runs2 b (by omega) h2
  by_cases h3 : b < 5120
  · exact runs3 b (by omega) h3
  by_cases h4 : b < 5376
  · exact runs4 b (by omega) h4
  by_cases h5 : b < 5632
  · exact runs5 b (by omega) h5
  by_cases h6 : b < 5888
  · exact runs6 b (by omega) h6
  by_cases h7 : b < 6144
  · exact runs7 b (by omega) h7
  by_cases h8 : b < 6400
  · exact runs8 b (by omega) h8
  by_cases h9 : b < 6656
  · exact runs9 b (by omega) h9
  by_cases h10 : b < 6912
  · exact runs10 b (by omega) h10
  by_cases h11 : b < 7168
  · exact runs11 b (by omega) h11
  by_cases h12 : b < 7424
  · exact runs12 b (by omega) h12
  by_cases h13 : b < 7680
  · exact runs13 b (by omega) h13
  by_cases h14 : b < 7936
  · exact runs14 b (by omega) h14
  exact runs15 b (by omega) hi

end Twelve

theorem cap12 {n a b : ℕ} (budget : Three.Budget) (frame : Score.FrameEstimate)
    (ht : Triple n) (f : Rep n a b) : b < 2^12 :=
  cap12_of_grids budget Twelve.grids_ok frame ht f

theorem Mid.conditional12 (cmp : Score.Comparison) (budget : Three.Budget)
    (all : Mid.FineCensus (2^12)) :
    ¬ ∃ n : ℕ, Nat.Powerful n ∧ Nat.Powerful (n+1) ∧ Nat.Powerful (n+2) :=
  Mid.conditional12_of_grids cmp budget Twelve.grids_ok all

theorem conditional12 (cmp : Score.Comparison) (budget : Three.Budget)
    (all : FineCensus (2^12)) :
    ¬ ∃ n : ℕ, Nat.Powerful n ∧ Nat.Powerful (n+1) ∧ Nat.Powerful (n+2) :=
  Mid.conditional12 cmp budget (Mid.of_old all)

theorem Square.conditional12 (cmp : Score.Comparison) (budget : Three.Budget)
    (sq : Square.NoSquare) (other : Square.Others (2^12)) :
    ¬ ∃ n : ℕ, Nat.Powerful n ∧ Nat.Powerful (n+1) ∧ Nat.Powerful (n+2) := by
  apply Square.conditional cmp sq
  intro n a b ht f hb _
  exact other n a b ht f hb (cap12 budget
    (Score.frame_of_interval (Score.interval_of_comparison cmp)) ht f)

end Erdos364.Sieve
