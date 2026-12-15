import JSP300.Frame
import JSP300.Remaining
namespace Erdos364

/-- Conditional assembly only. Both inputs remain proof obligations. -/
theorem noTriple_of_comparison_and_search
    (cmp : Score.Comparison) (rest : Remaining) :
    ¬ ∃ (n : ℕ), Nat.Powerful n ∧ Nat.Powerful (n + 1) ∧ Nat.Powerful (n + 2) :=
  noTriple_of_bounds (Score.height_of_comparison cmp) (enumeration_of_remaining rest)
end Erdos364
