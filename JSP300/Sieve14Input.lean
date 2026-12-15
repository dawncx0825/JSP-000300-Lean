import JSP300.SieveScore

namespace Erdos364.Sieve

/-- Refined logarithmic budget for the upper part of the remaining finite sieve. -/
def Budget14 : Prop :=
  ∀ {n a b : ℕ}, Triple n → Rep n a b → 27.4 ≤ Real.log n →
    0.34258 * Real.log a + 1.04577 * Real.log b ≤
      10.12 + fee2 (n.factorization 2) * Real.log 2 + fee3 (n.factorization 3) * Real.log 3

end Erdos364.Sieve
