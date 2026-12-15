import JSP300.Sieve15Base

namespace Erdos364.Sieve.Mid
open Low (Slice grid)

def slices : List Slice := [
  ⟨16384,17496,1944,2916,864,81⟩,
  ⟨17496,18432,1536,2304,729,72⟩,
  ⟨18432,19683,1296,2048,648,64⟩,
  ⟨19683,20736,1024,1728,486,48⟩,
  ⟨20736,23328,972,1458,432,48⟩,
  ⟨23328,24576,648,972,288,27⟩,
  ⟨24576,26244,576,864,243,24⟩,
  ⟨26244,27648,432,729,216,24⟩,
  ⟨27648,31104,384,576,192,18⟩,
  ⟨31104,32768,256,432,128,12⟩]

/-- The exact finite grid condition, with no analytic dependencies. -/
def Grids : Prop :=
  ∀ w ∈ slices, ∀ i, i < (w.odd+7)/8 → grid w i = true

end Erdos364.Sieve.Mid
