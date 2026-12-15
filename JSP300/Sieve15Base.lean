import JSP300.SieveFilter

namespace Erdos364.Sieve.Low

structure Slice where
  lo : ℕ
  hi : ℕ
  two : ℕ
  odd : ℕ
  rest : ℕ
  active : ℕ

def slices : List Slice := [
  ⟨32768,36864,972,1458,432,48⟩, ⟨36864,41472,648,1024,324,32⟩,
  ⟨41472,49152,486,729,216,24⟩, ⟨49152,55296,288,432,128,12⟩,
  ⟨55296,62208,192,288,96,9⟩, ⟨62208,65536,128,216,64,6⟩]

def Slice.valid (w : Slice) (a b : ℕ) : Prop :=
  ((a*b)%3=0 ∧ a < w.active) ∨
  ((a*b)%3 ≠ 0 ∧ (a%9=1 ∨ a%9=8) ∧
    (if a%2=1 then a < w.odd else if a%4=2 ∧ b%2=1 then a < w.two else a < w.rest))

def eligible (w : Slice) (a b : ℕ) : Prop :=
  2 ≤ a ∧ b%4 ≠ 0 ∧ (a%2=0 ∨ b%2=0) ∧ w.valid a b

instance eligDec (w : Slice) (a b : ℕ) : Decidable (eligible w a b) := by
  unfold eligible Slice.valid
  split_ifs <;> infer_instance

def grid (w : Slice) (i : ℕ) : Bool :=
  (List.range 8).all fun j =>
    let a := 8*i+j
    (List.range 12).all fun s =>
      let x := w.lo+s
      if eligible w a x then
        (List.range ((w.hi-x+11)/12)).all fun k =>
          let n := a^2*(x+12*k)^3
          2^66 ≤ n || filtered n
      else true

end Erdos364.Sieve.Low
