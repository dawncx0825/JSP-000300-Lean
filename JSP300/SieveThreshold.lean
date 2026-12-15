import JSP300.Sieve14Tight

namespace Erdos364.Sieve.Approx.Band

/-- Smallest positive multiple of 24 whose fifth power reaches the height. -/
def threshold (b : ℕ) : ℕ := 24 * (Nat.nthRoot 5 (Mid.limit b - 1) / 24 + 1)

end Erdos364.Sieve.Approx.Band
