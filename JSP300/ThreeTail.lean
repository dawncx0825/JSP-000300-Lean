import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.LinearCombination

namespace Erdos364.Three

abbrev Vec (b : ℕ) := Zsqrtd (-(b:ℤ))
abbrev Gate (b : ℕ) := ℕ → ℕ → Vec b → Bool
abbrev Step (b : ℕ) (α : Type) := ℕ → Vec b → α → Option α

def Tail (b T H : ℕ) (g : Gate b) : Prop :=
  ∀ {c d : ℕ} {t s : Vec b}, 0 < c → T < d → c^2*d^3 ≤ H →
    0 < t.re → 0 < t.im → 0 < s.im →
    t.re.natAbs.Coprime t.im.natAbs → s.re.natAbs.Coprime s.im.natAbs →
    t.norm = c → s.norm = d → |(t^2*s^3).re| = 1 →
    c.Coprime (2*b) → g (T+1) c t = true → False

def StepSound {b : ℕ} {α : Type} (T H : ℕ) (g : Gate b) (step : Step b α) : Prop :=
  ∀ {c d : ℕ} {t s : Vec b} {w w' : α}, 0 < c → T < d → c^2*d^3 ≤ H →
    0 < t.re → 0 < t.im → 0 < s.im →
    t.re.natAbs.Coprime t.im.natAbs → s.re.natAbs.Coprime s.im.natAbs →
    t.norm = c → s.norm = d → |(t^2*s^3).re| = 1 →
    c.Coprime (2*b) → g (T+1) c t = true → step c t w = some w' → False

def cap (T H : ℕ) := Nat.sqrt (H / (T+1)^3)
def rows (b T H : ℕ) := Nat.sqrt (cap T H / b)

def cell {b : ℕ} {α : Type} (T : ℕ) (g : Gate b) (step : Step b α)
    (y x : ℕ) (w : α) : Option α :=
  let c := x^2+b*y^2
  let t : Vec b := ⟨x,y⟩
  if g (T+1) c t && (c.gcd (2*b) == 1) && (x.gcd y == 1) then step c t w else some w

def feed {α : Type} (f : ℕ → α → Option α) : ℕ → ℕ → α → Option α
  | _, 0, w => some w
  | i, n+1, w => (f i w).bind (feed f (i+1) n)

def line {b : ℕ} {α : Type} (T H : ℕ) (g : Gate b) (step : Step b α)
    (y : ℕ) : α → Option α :=
  feed (cell T g step y) 1 (Nat.sqrt (cap T H - b*y^2))

def stream {b : ℕ} {α : Type} (T H : ℕ) (g : Gate b) (step : Step b α) :
    ℕ → ℕ → α → Option α :=
  feed (line T H g step)

def Covered {b : ℕ} {α : Type} (T H : ℕ) (g : Gate b) (step : Step b α)
    (start len : ℕ) : Prop :=
  ∃ w w', stream T H g step start len w = some w'

end Erdos364.Three
