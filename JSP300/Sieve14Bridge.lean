import JSP300.Sieve14Limits
import JSP300.Sieve15

namespace Erdos364.Sieve
namespace Mid
open Low (Slice)

lemma band_eligible {n a b : ℕ} (budget14 : Budget14) (frame : Score.FrameEstimate) (h : Triple n)
    (f : Rep n a b) (hb : 16384 ≤ b) {w : Slice} (hw : w ∈ slices) (hl : w.lo ≤ b) :
    Low.eligible w a b := by
  have ha := (stronger_cap h f (Score.height frame h f)).1
  refine ⟨ha,?_,?_,band_valid budget14 h f hb hw hl⟩
  · intro he
    exact Nat.prime_two.not_isUnit (f.sf 2 (Nat.dvd_of_mod_eq_zero he))
  · have hd : 2 ∣ n := dvd_trans (by decide : 2 ∣ 4) h.four
    rw [f.eq] at hd
    rcases Nat.prime_two.dvd_mul.mp hd with hd|hd
    · exact Or.inl (Nat.mod_eq_zero_of_dvd (Nat.prime_two.dvd_of_dvd_pow hd))
    · exact Or.inr (Nat.mod_eq_zero_of_dvd (Nat.prime_two.dvd_of_dvd_pow hd))

lemma upper_a {a b : ℕ} {w : Slice} (hw : w ∈ slices) (h : Low.eligible w a b) : a < w.odd := by
  have ht : w.active ≤ w.odd ∧ w.two ≤ w.odd ∧ w.rest ≤ w.odd := by
    simp only [slices,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  rcases h.2.2.2 with h|h
  · omega
  have hh := h.2.2
  split_ifs at hh <;> omega

lemma grid_sound {a b : ℕ} {w : Slice} (hw : w ∈ slices) (hl : w.lo ≤ b)
    (hu : b < w.hi) (h : Low.eligible w a b) (hn : a^2*b^3 < 2^66)
    (hgrid : ∀ i, i < (w.odd+7)/8 → Low.grid w i = true) : ¬ Triple (a^2*b^3) := by
  let i := a/8
  let j := a%8
  let s := (b-w.lo)%12
  let k := (b-w.lo)/12
  have ha := upper_a hw h
  have hi : i < (w.odd+7)/8 := by unfold i; omega
  have hj : j < 8 := by unfold j; omega
  have hs : s < 12 := by unfold s; omega
  have hk : k < (w.hi-(w.lo+s)+11)/12 := by unfold s k; omega
  have he : 8*i+j = a := by unfold i j; omega
  have hb : w.lo+s+12*k=b := by unfold s k; omega
  have h0 := List.all_eq_true.mp (hgrid i hi) j (List.mem_range.mpr hj)
  rw [he] at h0
  have h1 := List.all_eq_true.mp h0 s (List.mem_range.mpr hs)
  have hg := Low.remap (show Low.eligible w a (w.lo+s+12*k) by rwa [hb])
  simp only [hg,ite_true] at h1
  have h2 := List.all_eq_true.mp h1 k (List.mem_range.mpr hk)
  rw [hb] at h2
  simp only [Bool.or_eq_true,decide_eq_true_eq] at h2
  exact filtered_sound (h2.resolve_left hn.not_ge)


lemma size {a b : ℕ} {w : Slice} (hw : w ∈ slices) (hu : b < w.hi) (h : Low.eligible w a b) :
    a^2*b^3 < 2^66 := by
  have ha := upper_a hw h
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left ha.le 2)
    (Nat.pow_le_pow_left hu.le 3)).trans_lt ?_
  simp only [slices,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

end Mid

theorem cap14_of_grids {n a b : ℕ} (budget14 : Budget14) (grids : Mid.Grids)
    (frame : Score.FrameEstimate) (h : Triple n) (f : Rep n a b) : b < 2^14 := by
  by_contra! hb
  have hu := cap15 frame h f
  obtain ⟨w,hw,hlo,hhi⟩ := Mid.slices_cover hb hu
  have hgood := Mid.band_eligible budget14 frame h f hb hw hlo
  apply Mid.grid_sound hw hlo hhi hgood (Mid.size hw hhi hgood) (grids w hw)
  rwa [← f.eq]

theorem conditional14_of_grids (cmp : Score.Comparison) (budget14 : Budget14)
    (grids : Mid.Grids) (all : FineCensus (2^14)) :
    ¬ ∃ n : ℕ, Nat.Powerful n ∧ Nat.Powerful (n+1) ∧ Nat.Powerful (n+2) := by
  intro bad
  obtain ⟨n,h⟩ := centered.mp bad
  have frame := Score.frame_of_interval (Score.interval_of_comparison cmp)
  obtain ⟨a,b,c,d,s⟩ := h.search (Score.height frame)
  exact fine_exclude frame all h s (cap14_of_grids budget14 grids frame h s.center)

end Erdos364.Sieve
