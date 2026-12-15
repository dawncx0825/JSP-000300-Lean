import JSP300.Sieve12Limits
import JSP300.Sieve13

namespace Erdos364.Sieve
namespace Twelve

lemma bound_period (x b k : ℕ) : bound (x+108*k) b = bound x b := by
  have h3 : ((x+108*k)*b)%3 = (x*b)%3 := by
    rw [Nat.add_mul,show 108*k*b=3*(36*k*b) by ring]
    omega
  have h27 : (x+108*k)^2*b^3%27 = x^2*b^3%27 := by
    rw [Nat.mul_mod,Nat.mul_mod (x^2),Nat.pow_mod,Nat.pow_mod x,
      show (x+108*k)%27=x%27 by omega]
  simp only [bound,select,near,h3,h27,show (x+108*k)%2 = x%2 by omega,
    show (x+108*k)%4 = x%4 by omega, show (x+108*k)%9 = x%9 by omega]

lemma row_sound {a b n : ℕ} (budget : Three.Budget) (frame : Score.FrameEstimate)
    (ht : Triple n) (f : Rep n a b) (hb : 4096 ≤ b) (hu : b < 8192)
    (ok : row b = true) : False := by
  let g := b.gcd Lower.testProduct
  have hcop : g.gcd (b/g) = 1 := by
    have hmul : g*(b/g) = b := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have hs : Squarefree (g*(b/g)) := by rw [hmul]; exact f.sf
    exact (Nat.squarefree_mul_iff.mp hs).1.gcd_eq_one
  change (g.gcd (b/g) != 1 || _) = true at ok
  simp only [hcop,bne_self_eq_false,Bool.false_or] at ok
  have ha := (stronger_cap ht f (Score.height frame ht f)).1
  let j := (a-2)%108
  let k := (a-2)/108
  let x := j+2
  have hj : j < 108 := by unfold j; omega
  have hx : x+108*k = a := by unfold x j k; omega
  have hh := bound_ok budget ht f hb hu
  rw [← hx,bound_period] at hh
  have hm : x+108*k < (bound x b+b^3-1)/b^3 := by
    apply (Nat.le_div_iff_mul_le (pow_pos f.bpos _)).mpr
    rw [Nat.succ_mul]
    omega
  have hk : k < (((bound x b+b^3-1)/b^3)+107-x)/108 := by omega
  have h1 := List.all_eq_true.mp ok j (List.mem_range.mpr hj)
  have h2 := List.all_eq_true.mp h1 k (List.mem_range.mpr hk)
  change reject ((x+108*k)^2*b^3) = true at h2
  rw [hx,← f.eq] at h2
  exact reject_sound h2 ht

end Twelve

theorem cap12_of_grids {n a b : ℕ} (budget : Three.Budget) (grids : Twelve.Grids)
    (frame : Score.FrameEstimate) (ht : Triple n) (f : Rep n a b) : b < 2^12 := by
  by_contra! hb
  have hu := cap13 (Twelve.budget14 budget) frame ht f
  exact Twelve.row_sound budget frame ht f hb hu (grids b hb hu)

theorem Mid.conditional12_of_grids (cmp : Score.Comparison) (budget : Three.Budget)
    (grids : Twelve.Grids) (all : Mid.FineCensus (2^12)) :
    ¬ ∃ n : ℕ, Nat.Powerful n ∧ Nat.Powerful (n+1) ∧ Nat.Powerful (n+2) := by
  intro bad
  obtain ⟨n,h⟩ := centered.mp bad
  have frame := Score.frame_of_interval (Score.interval_of_comparison cmp)
  obtain ⟨a,b,c,d,s⟩ := h.search (Score.height frame)
  exact Mid.fine_exclude (Twelve.budget14 budget) (by decide : 2^12 ≤ (2:ℕ)^14) all h s
    (cap12_of_grids budget grids frame h s.center)

end Erdos364.Sieve
