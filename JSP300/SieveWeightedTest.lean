import JSP300.SieveWeighted

namespace Erdos364.Sieve.Weighted
open Erdos364.Long
set_option maxHeartbeats 20000000
set_option maxRecDepth 8000

def c0 : Certificate (-32447) :=
  ⟨⟨21390,69⟩,⟨21907,-344⟩,⟨-310,1⟩,⟨10919,103⟩,166⟩

def c1 : Certificate (-32654) :=
  ⟨⟨-12346,59⟩,⟨69981,384⟩,⟨-517,1⟩,⟨-4591,-74⟩,35⟩

theorem duo :
    (run 207 103 32447 1300 c0 && run 207 103 32654 1000 c1) = true := by
  decide +kernel

theorem rows : FineRow 32447 207 103 ∧ FineRow 32654 207 103 := by
  have h := duo
  rw [Bool.and_eq_true] at h
  exact ⟨sound (C:=208) (by decide) ⟨1,-1,0,by decide⟩ (by decide) h.1,
    sound (C:=209) (by decide) ⟨1,-1,0,by decide⟩ (by decide) h.2⟩

end Erdos364.Sieve.Weighted
