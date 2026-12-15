import RelativePrime
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing

namespace Erdos364.Relative.AP12
noncomputable section

/-- The real character of discriminant 12, first as a finite integer table. -/
def table (x : ZMod 12) : ℤ :=
  if x.val = 1 ∨ x.val = 11 then 1 else if x.val = 5 ∨ x.val = 7 then -1 else 0

lemma table_mul : ∀ x y : ZMod 12, table (x*y) = table x * table y := by decide

lemma table_unit : ∀ x : ZMod 12, table x ≠ 0 → x*x = 1 := by decide

def chi : DirichletCharacter ℂ 12 where
  toFun x := table x
  map_one' := by rw [show table 1 = 1 by decide,Int.cast_one]
  map_mul' x y := by rw [table_mul,Int.cast_mul]
  map_nonunit' x hx := by
    have h : table x = 0 := by
      by_contra hh
      exact hx ⟨⟨x,x,table_unit x hh,table_unit x hh⟩,rfl⟩
    rw [h,Int.cast_zero]

lemma chi_nontrivial : chi ≠ 1 := by
  intro h
  have hu : IsUnit (5 : ZMod 12) := ⟨⟨5,5,by decide,by decide⟩,rfl⟩
  have hh : chi 5 = -1 := by
    change (table 5:ℂ) = -1
    rw [show table 5 = -1 by decide]; norm_num
  rw [h,MulChar.one_apply hu] at hh
  norm_num at hh

def sign (n : ℕ) : ℝ := table n

lemma chi_eq (n : ℕ) : chi n = (sign n : ℂ) := by
  change (table n:ℂ) = ((table n:ℝ):ℂ)
  norm_cast

lemma sign_cases (n : ℕ) : sign n = 1 ∨ sign n = -1 ∨ sign n = 0 := by
  unfold sign table
  split_ifs <;> simp

lemma sign_bound (n : ℕ) : |sign n| ≤ 1 := by
  rcases sign_cases n with h|h|h <;> simp [h]

open scoped Classical in
lemma sign_prime (p : Nat.Primes) :
    sign p.val = if split12 p then 1 else if inert12 p then -1 else 0 := by
  simp only [sign,table,ZMod.val_natCast,split12,inert12]
  split_ifs <;> simp_all

/-- Partial sums telescope without using a complex character sum estimate. -/
def prefixValue (x : ZMod 12) : ℤ :=
  if 1 ≤ x.val ∧ x.val ≤ 4 then 1 else if 7 ≤ x.val ∧ x.val ≤ 10 then -1 else 0

lemma prefix_step : ∀ x : ZMod 12, prefixValue x + table (x+1) = prefixValue (x+1) := by
  decide

lemma partial_sum (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, sign k = (prefixValue n : ℝ) := by
  induction n with
  | zero => simp [show prefixValue 0 = 0 by decide]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega),ih,sign,Nat.cast_succ,← Int.cast_add,prefix_step]

lemma partial_bound (n : ℕ) : |∑ k ∈ Finset.Icc 1 n, sign k| ≤ 1 := by
  rw [partial_sum]
  unfold prefixValue
  split_ifs <;> simp

end
end Erdos364.Relative.AP12
