import JSP300.Sieve13Run15
import JSP300.Sieve13Bridge

namespace Erdos364.Sieve
namespace Lower

theorem grids_ok : Grids := by
  intro i hi
  by_cases h0 : i < 128
  · exact runs0 i (by omega) h0
  by_cases h1 : i < 256
  · exact runs1 i (by omega) h1
  by_cases h2 : i < 384
  · exact runs2 i (by omega) h2
  by_cases h3 : i < 512
  · exact runs3 i (by omega) h3
  by_cases h4 : i < 640
  · exact runs4 i (by omega) h4
  by_cases h5 : i < 768
  · exact runs5 i (by omega) h5
  by_cases h6 : i < 896
  · exact runs6 i (by omega) h6
  by_cases h7 : i < 1024
  · exact runs7 i (by omega) h7
  by_cases h8 : i < 1152
  · exact runs8 i (by omega) h8
  by_cases h9 : i < 1280
  · exact runs9 i (by omega) h9
  by_cases h10 : i < 1408
  · exact runs10 i (by omega) h10
  by_cases h11 : i < 1536
  · exact runs11 i (by omega) h11
  by_cases h12 : i < 1664
  · exact runs12 i (by omega) h12
  by_cases h13 : i < 1792
  · exact runs13 i (by omega) h13
  by_cases h14 : i < 1920
  · exact runs14 i (by omega) h14
  exact runs15 i (by omega) hi

end Lower

theorem cap13 {n a b : ℕ} (budget : Budget14) (frame : Score.FrameEstimate)
    (ht : Triple n) (f : Rep n a b) : b < 2^13 :=
  cap13_of_grids budget Lower.grids_ok frame ht f

theorem Mid.conditional13 (cmp : Score.Comparison) (budget : Budget14)
    (all : Mid.FineCensus (2^13)) :
    ¬ ∃ n : ℕ, Nat.Powerful n ∧ Nat.Powerful (n+1) ∧ Nat.Powerful (n+2) :=
  Mid.conditional13_of_grids cmp budget Lower.grids_ok all

theorem conditional13 (cmp : Score.Comparison) (budget : Budget14)
    (all : FineCensus (2^13)) :
    ¬ ∃ n : ℕ, Nat.Powerful n ∧ Nat.Powerful (n+1) ∧ Nat.Powerful (n+2) :=
  Mid.conditional13 cmp budget (Mid.of_old all)

theorem Square.conditional13 (cmp : Score.Comparison) (budget : Budget14)
    (sq : Square.NoSquare) (other : Square.Others (2^13)) :
    ¬ ∃ n : ℕ, Nat.Powerful n ∧ Nat.Powerful (n+1) ∧ Nat.Powerful (n+2) := by
  apply Square.conditional cmp sq
  intro n a b ht f hb _
  exact other n a b ht f hb (cap13 budget
    (Score.frame_of_interval (Score.interval_of_comparison cmp)) ht f)

end Erdos364.Sieve
