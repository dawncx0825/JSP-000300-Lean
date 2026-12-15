import JSP300.Cone
namespace Erdos364.Cone

def row (b : ℕ) : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | d, r::rs => check b d r && row b (d+2) rs

theorem row_complete {n a b c d : ℕ} (s : Search n a b c d)
    {l : ℕ} (rs : List (List ℕ)) (ok : row b l rs = true)
    (lo : l ≤ d) (hi : d < l + 2*rs.length) (par : d%2 = l%2) :
    n ∈ candidateCenters := by
  induction rs generalizing l with
  | nil => simp at hi; omega
  | cons r rs ih =>
    simp only [row, Bool.and_eq_true] at ok
    rw [List.length_cons] at hi
    by_cases h : d = l
    · subst l; exact covered s r ok.1
    exact ih ok.2 (by omega) (by omega) (by omega)

def box : ℕ → List (List (List ℕ)) → Bool
  | _, [] => true
  | b, rs::rows => (rs.length == 16) && row b 1 rs && box (b+1) rows

theorem box_complete {n a b c d : ℕ} (s : Search n a b c d)
    {l : ℕ} (rows : List (List (List ℕ))) (ok : box l rows = true)
    (lo : l ≤ b) (hi : b < l + rows.length) (hd : d ≤ 32) (ho : d%2 = 1) :
    n ∈ candidateCenters := by
  induction rows generalizing l with
  | nil => simp at hi; omega
  | cons rs rows ih =>
    simp only [box, Bool.and_eq_true,beq_iff_eq] at ok
    rw [List.length_cons] at hi
    by_cases h : b = l
    · subst l
      have := ok.1.1
      exact row_complete s rs ok.1.2 (by omega) (by omega) ho
    exact ih ok.2 (by omega) (by omega)
end Erdos364.Cone
