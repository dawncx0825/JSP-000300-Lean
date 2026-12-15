import JSP300.SieveBands
import JSP300.SieveFilter

namespace Erdos364.Sieve

instance validDec (w : Band) (a b : ℕ) : Decidable (w.valid a b) := by
  unfold Band.valid
  split_ifs <;> infer_instance

def eligible (w : Band) (a b : ℕ) : Prop :=
  2 ≤ a ∧ b%4 ≠ 0 ∧ (a%2=0 ∨ b%2=0) ∧ w.valid a b

instance eligDec (w : Band) (a b : ℕ) : Decidable (eligible w a b) := by
  unfold eligible
  infer_instance

def grid (w : Band) (i : ℕ) : Bool :=
  (List.range 8).all fun j =>
    let a := 8*i+j
    (List.range 12).all fun s =>
      let x := w.lo+s
      if eligible w a x then
        (List.range ((w.hi-x+11)/12)).all fun k => filtered (a^2*(x+12*k)^3)
      else true

lemma remap {x a k : ℕ} {w : Band} (h : eligible w a (x+12*k)) :
    eligible w a x := by
  have h3 : (a*(x+12*k))%3 = (a*x)%3 := by
    rw [Nat.mul_add,show a*(12*k)=3*(4*a*k) by ring]
    omega
  unfold eligible Band.valid at *
  rw [h3] at h
  simp only [show (x+12*k)%2 = x%2 by omega,
    show (x+12*k)%4 = x%4 by omega] at h
  obtain ⟨ha,hb,hp,hv⟩ := h
  exact ⟨ha,hb,hp,hv.imp_left (fun g => ⟨g.1,g.2.1,by omega⟩)⟩

lemma band_eligible {n a b : ℕ} (frame : Score.FrameEstimate) (h : Triple n)
    (f : Rep n a b) (hb : 65536 ≤ b) {w : Band} (hw : w ∈ bands) (hl : w.lo ≤ b) :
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

lemma upper_a {a b : ℕ} {w : Band} (hw : w ∈ bands) (h : eligible w a b) : a < w.odd := by
  have ht : 6 ≤ w.odd ∧ w.two ≤ w.odd ∧ w.rest ≤ w.odd := by
    simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  rcases h.2.2.2 with h|h
  · omega
  have hh := h.2.2
  split_ifs at hh <;> omega

lemma grid_sound {a b : ℕ} {w : Band} (hw : w ∈ bands) (hl : w.lo ≤ b)
    (hu : b < w.hi) (h : eligible w a b)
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
  exact filtered_sound h2

end Erdos364.Sieve
