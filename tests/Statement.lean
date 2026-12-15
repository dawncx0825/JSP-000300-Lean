import Solution

/- Restate the pinned predicate without using the project abbreviation. -/
namespace StatementCheck

def full (k n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p ^ k ∣ n
abbrev powerful : ℕ → Prop := full 2

theorem definition_eq : Nat.Powerful = powerful := rfl

theorem original :
    ¬ ∃ (n : ℕ), powerful n ∧ powerful (n + 1) ∧ powerful (n + 2) :=
  Erdos364.erdos_364

end StatementCheck

#check Erdos364.erdos_364
#print axioms Erdos364.erdos_364
#print axioms StatementCheck.original
