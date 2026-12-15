import JSP300.Sieve15Limits
import JSP300.Sieve15Run5
import JSP300.SieveFine

namespace Erdos364.Sieve
namespace Low

theorem grids_ok {w : Slice} (hw : w ∈ slices) :
    ∀ i, i < (w.odd+7)/8 → grid w i = true := by
  simp only [slices,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl
  · exact runs0
  · exact runs1
  · exact runs2
  · exact runs3
  · exact runs4
  · exact runs5

lemma remap {x a k : ℕ} {w : Slice} (h : eligible w a (x+12*k)) :
    eligible w a x := by
  have h3 : (a*(x+12*k))%3 = (a*x)%3 := by
    rw [Nat.mul_add,show a*(12*k)=3*(4*a*k) by ring]
    omega
  unfold eligible Slice.valid at *
  rw [h3] at h
  simp only [show (x+12*k)%2 = x%2 by omega,
    show (x+12*k)%4 = x%4 by omega] at h
  obtain ⟨ha,hb,hp,hv⟩ := h
  exact ⟨ha,hb,hp,hv⟩

lemma band_eligible {n a b : ℕ} (frame : Score.FrameEstimate) (h : Triple n)
    (f : Rep n a b) (hb : 32768 ≤ b) {w : Slice} (hw : w ∈ slices) (hl : w.lo ≤ b) :
    eligible w a b := by
  have ha := (stronger_cap h f (Score.height frame h f)).1
  refine ⟨ha,?_,?_,band_valid frame h f hb hw hl⟩
  · intro he
    exact Nat.prime_two.not_isUnit (f.sf 2 (Nat.dvd_of_mod_eq_zero he))
  · have hd : 2 ∣ n := dvd_trans (by decide : 2 ∣ 4) h.four
    rw [f.eq] at hd
    rcases Nat.prime_two.dvd_mul.mp hd with hd|hd
    · exact Or.inl (Nat.mod_eq_zero_of_dvd (Nat.prime_two.dvd_of_dvd_pow hd))
    · exact Or.inr (Nat.mod_eq_zero_of_dvd (Nat.prime_two.dvd_of_dvd_pow hd))

lemma upper_a {a b : ℕ} {w : Slice} (hw : w ∈ slices) (h : eligible w a b) : a < w.odd := by
  have ht : w.active ≤ w.odd ∧ w.two ≤ w.odd ∧ w.rest ≤ w.odd := by
    simp only [slices,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  rcases h.2.2.2 with h|h
  · omega
  have hh := h.2.2
  split_ifs at hh <;> omega

lemma grid_sound {a b : ℕ} {w : Slice} (hw : w ∈ slices) (hl : w.lo ≤ b)
    (hu : b < w.hi) (h : eligible w a b) (hn : a^2*b^3 < 2^66)
    (hgrid : ∀ i, i < (w.odd+7)/8 → grid w i = true) : ¬ Triple (a^2*b^3) := by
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
  have hg := remap (show eligible w a (w.lo+s+12*k) by rwa [hb])
  simp only [hg,ite_true] at h1
  have h2 := List.all_eq_true.mp h1 k (List.mem_range.mpr hk)
  rw [hb] at h2
  simp only [Bool.or_eq_true,decide_eq_true_eq] at h2
  exact filtered_sound (h2.resolve_left hn.not_ge)

end Low

theorem cap15 {n a b : ℕ} (frame : Score.FrameEstimate) (h : Triple n) (f : Rep n a b) :
    b < 2^15 := by
  by_contra! hb
  have hu := cap16 frame h f
  obtain ⟨w,hw,hlo,hhi⟩ := Low.slices_cover hb hu
  have hgood := Low.band_eligible frame h f hb hw hlo
  have hn : a^2*b^3 < 2^66 := by
    rw [← f.eq]
    have he : exponent b ≤ 111 := by
      unfold exponent sizeCut
      simp only [show 32768 ≤ b from hb,ite_true]
      omega
    have ht : n*b^3 < 2^111 := (tight frame h f).trans_le
      (Nat.pow_le_pow_right (by decide : 0<2) he)
    by_contra! hbad
    have hl := Nat.mul_le_mul hbad (Nat.pow_le_pow_left hb 3)
    exact ht.not_ge hl
  apply Low.grid_sound hw hlo hhi hgood hn (Low.grids_ok hw)
  rwa [← f.eq]

theorem conditional15 (cmp : Score.Comparison) (all : FineCensus (2^15)) :
    ¬ ∃ n : ℕ, Nat.Powerful n ∧ Nat.Powerful (n+1) ∧ Nat.Powerful (n+2) := by
  intro bad
  obtain ⟨n,h⟩ := centered.mp bad
  have frame := Score.frame_of_interval (Score.interval_of_comparison cmp)
  obtain ⟨a,b,c,d,s⟩ := h.search (Score.height frame)
  exact fine_exclude frame all h s (cap15 frame h s.center)

end Erdos364.Sieve
