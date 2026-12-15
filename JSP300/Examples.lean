import JSP300.LongSearch
import JSP300.Table
namespace Erdos364.Long
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

private theorem quadTest : check 50952413380206180 (fun m => candidateCenters.contains (m^2-1))
    48 ⟨1,0,2⟩ (.quad 1 0 (-2)) = true := by decide +kernel

theorem quadratic_case {j k : ℕ} (hj : 0 < j) (hk : 0 < k)
    (he : ((j:ℤ)^2 - 2*(k:ℤ)^2).natAbs = 1)
    (hb : ((j^2+2*k^2)^2-1)*2^3 ≤ 2^114) :
    (j^2+2*k^2)^2-1 ∈ candidateCenters := by
  have hcap : j^2+2*k^2 ≤ 50952413380206180 := by
    by_contra! h
    have hh := Nat.pow_le_pow_left (show 50952413380206181 ≤ j^2+2*k^2 from h) 2
    omega
  have := complete quadTest hj hk (by simpa [Norm.eval] using hcap)
    (by simpa [Form.eval,sub_eq_add_neg] using he)
  simpa [Norm.eval] using this

private theorem cubeTest : check 17738624694 (fun m => m == 5)
    448 ⟨1,0,1⟩ (.cube (-11) 60 11 (-60)) = true := by decide +kernel

theorem cubic_case {j k : ℕ} (hj : 0 < j) (hk : 0 < k)
    (he : (-11*(j:ℤ)^3 + 180*(j:ℤ)^2*k + 33*(j:ℤ)*k^2 - 60*(k:ℤ)^3).natAbs = 1)
    (hb : 61^2*(j^2+k^2)^3-1 ≤ 2^114) :
    61^2*(j^2+k^2)^3-1 = 465124 := by
  have hcap : j^2+k^2 ≤ 17738624694 := by
    by_contra! h
    have hh := Nat.pow_le_pow_left (show 17738624695 ≤ j^2+k^2 from h) 3
    omega
  have hh := complete cubeTest hj hk (by simpa [Norm.eval] using hcap)
    (by convert he using 2; simp only [Form.eval]; ring)
  have hm : j^2+k^2 = 5 := by simpa [Norm.eval] using hh
  rw [hm]
  decide

end Erdos364.Long
