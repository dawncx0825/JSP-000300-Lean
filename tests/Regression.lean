import JSP300
open Erdos364
-- Reject an incomplete path and a corrupted Lucas input.
example : Cone.check 2 1 [2,1] = false := by decide +kernel
example : Lucas.check 7 2 3 [2,3] = false := by decide +kernel
example : Lucas.check 7 3 3 [2,3] = true := by decide +kernel
example : Rep 32 2 2 := ⟨by decide,by decide,Nat.prime_two.squarefree,by decide⟩
example : ¬ Nat.Powerful 2 := obstruction Nat.prime_two dvd_rfl (by decide)
example : ∀ {a c n : ℕ}, Search n a 430 c 1 → ¬ Nat.Powerful (n-1) := by
  intro a c n s
  exact known_exclusion s (by decide +kernel)
open Erdos364.Order1022
example : Erdos364.Lattice.indexOK 27 g 3 u v = true := by decide +kernel
example : Erdos364.Lattice.indexOK 27 g 3 u u = false := by decide +kernel
example : Long.gramOK 27 3 u v = false := by decide +kernel
example : Long.cover 27 3 1 10249935337 (fun _ => true) (Long.quadForm 27 s) u v = false :=
  by decide +kernel

-- A floor quotient can be square when exact division fails.
example : (7632673^3-1)/258^3 = 5088449^2 ∧ (7632673^3-1)%258^3 = 5724504 ∧
    Lift.skip 258 1 7632673 = true := by decide +kernel
example : (8459629^3-1)/267^3 = 5639753^2 ∧ (8459629^3-1)%267^3 = 6344721 ∧
    Lift.skip 267 1 8459629 = true := by decide +kernel

-- A genuine pair must be retained. Here 8 = 2³ and 9 = 3².
example : Lift.skip 2 3 1 = false := by decide +kernel
example : Lift.Sift.square (2^64-1) = false := by decide +kernel

-- Running out of fuel or discovering a unit on an interior ray rejects the word.
example : Fraction.sector 1 100 64 0 ⟨1,0,2⟩ (.cube 2 0 0 (-1)) 0 = none := by
  decide +kernel
example : Fraction.sector 1 100 64 4 ⟨1,0,2⟩ (.cube 2 0 0 (-1)) 0 = none := by
  decide +kernel

-- Invalid residue masks cannot erase a represented unit.
example : Three.Mask.valid 1 (⟨1,0⟩ : Three.Vec 5) ⟨0,1⟩ ⟨1,0⟩ ⟨0,1⟩ 1 = false := by
  decide +kernel
