import ThreePadic

/-! The relative comparison can raise d to zero at every place over 3
when 27 divides the product of the neighbours. The row, its stability,
and all of its Archimedean costs are unchanged. -/
namespace Erdos364.Relative.Three

open NumberField OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith
open Stability Real CoverField
open scoped Classical
set_option maxHeartbeats 120000
noncomputable section

variable {F E K : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Field K] [NumberField K] [Algebra F E] [Algebra E K] {n : ℕ}
  {p : Nat.Primes} {u q : E} {ζ z I r : K}

def reset (f : Flag F) (p : Nat.Primes) : Flag F :=
  { f with d := if p.val = 3 then 0 else f.d
           d_le := by split; exact f.c_nonneg; exact f.d_le }

def Admits (A : Input F E) : Prop :=
  ∀ (v : FinPlace E), v.resPrime.val = 3 →
    ∀ {p : Nat.Primes} (σ : E →+* ℂ_[p]), (PPlace.ofHom p σ).val = v →
    ∀ J : Jet ℂ_[p] ℂ_[p], J.Good (σ (algebraMap F E (A.r : F))) →
      ‖J.D (σ ((A.flag v).slope (fun i => (A.x i:E))))‖ ≤ 1

def patch (A : Input F E) (h : Admits A) : Input F E :=
  { A with
    flag := fun v => reset (A.flag v) v.resPrime
    fits := by
      intro v
      refine ⟨(A.fits v).1,(A.fits v).2.1,?_⟩
      intro p σ he J hg
      have hh : (reset (A.flag v) v.resPrime).d =
          (if v.resPrime.val = 3 then 0 else (A.flag v).d) := rfl
      rw [hh]
      split
      · rw [neg_zero,exp_zero]; exact h v ‹_› σ he J hg
      · exact (A.fits v).2.2 σ he J hg
    stable := A.stable
    finite := A.finite.subset (by
      intro v hv hn
      apply hv
      exact ⟨hn.1,hn.2.1,by simp only [reset,hn.2.2,ite_self]⟩) }

end
end Erdos364.Relative.Three
