import JSP300.Sieve13Limits
import JSP300.Sieve14

namespace Erdos364.Sieve
namespace Lower

lemma bound_period (x b k : ℕ) : bound (x+36*k) b = bound x b := by
  have h3 : ((x+36*k)*b)%3 = (x*b)%3 := by
    rw [Nat.add_mul,show 36*k*b=3*(12*k*b) by ring]
    omega
  simp only [bound,h3,show (x+36*k)%2 = x%2 by omega,
    show (x+36*k)%4 = x%4 by omega, show (x+36*k)%9 = x%9 by omega]

lemma row_sound {a b n : ℕ} (budget : Budget14) (frame : Score.FrameEstimate)
    (ht : Triple n) (f : Rep n a b) (hb : 8192 ≤ b) (ok : row b = true) : False := by
  let g := b.gcd testProduct
  have hcop : g.gcd (b/g) = 1 := by
    have hmul : g*(b/g) = b := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have hs : Squarefree (g*(b/g)) := by rw [hmul]; exact f.sf
    exact (Nat.squarefree_mul_iff.mp hs).1.gcd_eq_one
  change (g.gcd (b/g) != 1 || _) = true at ok
  simp only [hcop,bne_self_eq_false,Bool.false_or] at ok
  have ha := (stronger_cap ht f (Score.height frame ht f)).1
  let j := (a-2)%36
  let k := (a-2)/36
  let x := j+2
  have hj : j < 36 := by unfold j; omega
  have hx : x+36*k = a := by unfold x j k; omega
  have hh := bound_ok budget ht f ha hb
  rw [← hx,bound_period] at hh
  have hm : x+36*k < (bound x b+b^3-1)/b^3 := by
    apply (Nat.le_div_iff_mul_le (pow_pos f.bpos _)).mpr
    rw [Nat.succ_mul]
    omega
  have hk : k < (((bound x b+b^3-1)/b^3)+35-x)/36 := by omega
  have h1 := List.all_eq_true.mp ok j (List.mem_range.mpr hj)
  have h2 := List.all_eq_true.mp h1 k (List.mem_range.mpr hk)
  change (filtered ((x+36*k)^2*b^3) || (x+36*k)^2*b^3 == residual) = true at h2
  rw [hx,← f.eq] at h2
  simp only [Bool.or_eq_true,beq_iff_eq] at h2
  rcases h2 with h|h
  · exact filtered_sound h ht
  exact residual_out (h ▸ ht)

lemma grid_row (hg : Grids) {b : ℕ} (hl : 8192 ≤ b) (hu : b < 16384) : row b = true := by
  let i := (b-8192)/4
  let j := (b-8192)%4
  have h := List.all_eq_true.mp (hg i (by unfold i; omega)) j (List.mem_range.mpr
    (by unfold j; omega))
  rwa [show 8192+4*i+j=b by unfold i j; omega] at h

end Lower

theorem cap13_of_grids {n a b : ℕ} (budget : Budget14) (grids : Lower.Grids)
    (frame : Score.FrameEstimate) (ht : Triple n) (f : Rep n a b) : b < 2^13 := by
  by_contra! hb
  exact Lower.row_sound budget frame ht f hb (Lower.grid_row grids hb (cap14 budget frame ht f))

theorem Mid.conditional13_of_grids (cmp : Score.Comparison) (budget : Budget14)
    (grids : Lower.Grids) (all : Mid.FineCensus (2^13)) :
    ¬ ∃ n : ℕ, Nat.Powerful n ∧ Nat.Powerful (n+1) ∧ Nat.Powerful (n+2) := by
  intro bad
  obtain ⟨n,h⟩ := centered.mp bad
  have frame := Score.frame_of_interval (Score.interval_of_comparison cmp)
  obtain ⟨a,b,c,d,s⟩ := h.search (Score.height frame)
  exact Mid.fine_exclude budget (by decide : 2^13 ≤ (2:ℕ)^14) all h s
    (cap13_of_grids budget grids frame h s.center)

end Erdos364.Sieve
