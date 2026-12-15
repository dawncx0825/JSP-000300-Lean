import JSP300.Boxes
namespace Erdos364
open Nat

theorem small_kernels {n a b c d : ℕ} (s : Search n a b c d)
    (hb : b ≤ 32) (hd : d ≤ 32) : n ∈ candidateCenters := by
  have h2 : d ∣ n+1 := by
    rw [s.next.eq]
    exact dvd_mul_of_dvd_right (dvd_pow_self d (by decide : 3 ≠ 0)) _
  have ho : d%2 = 1 := by
    by_contra he
    have := dvd_trans (show 2 ∣ d by omega) h2
    have := s.four
    omega
  exact Cone.rectangle s hb hd ho

theorem Rep.cube {n a b : ℕ} (f : Rep n a b) : b^3 ≤ n := by
  rw [f.eq]
  exact Nat.le_mul_of_pos_left _ (pow_pos f.apos _)

private theorem small_cube {k : ℕ} (h : k^3 < 33^3) : k ≤ 32 := by
  by_contra! hh
  exact (not_lt_of_ge (Nat.pow_le_pow_left (show 33 ≤ k by omega) 3)) h

/-- Unconditional end-to-end regression. No analytic estimate is needed. -/
theorem bounded {n : ℕ} (hsmall : n+1 < 33^3) : ¬ Triple n := by
  intro h
  obtain ⟨a,b,f⟩ := decompose (Nat.zero_lt_one.trans h.big) h.mid
  obtain ⟨c,d,g⟩ := decompose (Nat.succ_pos n) h.right
  have hn : n < 33^3 := by omega
  have hb := small_cube (f.cube.trans_lt hn)
  have hd := small_cube (g.cube.trans_lt hsmall)
  have cap : n*b^3 ≤ 2^114 :=
    (Nat.mul_le_mul hn.le (f.cube.trans hn.le)).trans (by decide)
  have s : Search n a b c d := ⟨h.big,h.four,f,g,cap⟩
  exact candidate_exclusion n (small_kernels s hb hd) h.left
end Erdos364
