import JSP300.ThreeBudget
import JSP300.ThreeResidue

namespace Erdos364.Three

def broad (t : T) : Bool :=
  let p := (t.re + t.im*4)%9
  let m := (t.re - t.im*4)%9
  p == 4 || p == 5 || m == 4 || m == 5

def narrow (t : T) : Bool :=
  let p := (t.re + t.im*4)%9
  let m := (t.re - t.im*4)%9
  ((p == 3 || p == 6) && (m == 4 || m == 5)) ||
  ((p == 4 || p == 5) && (m == 3 || m == 6))

private lemma pval (t : T) : (t.re + t.im*4)%9 = ((pos t).val : ℤ) := by
  have he : pos t = ((t.re + t.im*4:ℤ):Z) := by
    rw [Int.cast_add,Int.cast_mul,Int.cast_ofNat]; rfl
  rw [he,ZMod.val_intCast]; rfl

private lemma mval (t : T) : (t.re - t.im*4)%9 = ((neg t).val : ℤ) := by
  have he : neg t = ((t.re - t.im*4:ℤ):Z) := by
    rw [Int.cast_sub,Int.cast_mul,Int.cast_ofNat,sub_eq_add_neg,← mul_neg]; rfl
  rw [he,ZMod.val_intCast]; rfl

/-- A necessary condition on the short vector t of norm c.
D is any lower bound for the norm d of the other vector. -/
def gate (D c : ℕ) (t : T) : Bool :=
  let l := c^2*D^3
  (decide (l ≤ 2^105) && narrow t) ||
  (decide (l ≤ 2^95) && (c%9 == 1 || c%9 == 8)) ||
  (decide (l ≤ 2^87) && broad t)

private lemma active : ∀ x y : Z, x^2*y^3=1 → x=1 ∨ x=8 := by
  decide +kernel

variable {n a c d D : ℕ} {t s : T}

private lemma active_residue (f : Rep n a 2) (hd : 3 ∣ a)
    (h : c^2*d^3 = n+1) : c%9 = 1 ∨ c%9 = 8 := by
  have h9 : 9 ∣ n := by rw [f.eq]; exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hd 2) _
  have hh : ((c:Z)^2*d^3) = 1 := by
    rw [← Nat.cast_pow,← Nat.cast_pow,← Nat.cast_mul,h,Nat.cast_add,
      (ZMod.natCast_eq_zero_iff _ _).mpr h9,Nat.cast_one,zero_add]
  have he := active _ _ hh
  rcases he with he|he
  · left; exact congrArg (fun x : Z => x.val) he
  · right; exact congrArg (fun x : Z => x.val) he

private lemma right_nine (h : Triple n) (f : Rep n a 2)
    (hh : ¬3 ∣ a) : 9 ∣ n+1 := by
  apply powerful_iff.mp h.right 3 Nat.prime_three
  rw [f.eq,Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mul_mod,Nat.pow_mod]
  rcases (show a%3=1 ∨ a%3=2 by omega) with ha|ha <;> rw [ha] <;> decide

theorem gate_sound (hb : Budget) (h : Triple n) (f : Rep n a 2)
    (ht : t.norm = c) (hs : s.norm = d) (hr : |(t^2*s^3).re| = 1)
    (he : c^2*d^3 = n+1) (hle : D ≤ d) : gate D c t = true := by
  have hn := height_two hb h f
  have hh : c^2*D^3 ≤ 2^(bits2 a n) := by
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle 3)).trans
    rw [he]; exact hn
  simp only [gate,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  unfold bits2 at hh
  by_cases h27 : 27 ∣ n+1
  · have h9 := dvd_trans (by decide : 9 ∣ 27) h27
    rw [← he] at h9
    have ht' : broad t = true := by
      simp only [broad,pval,mval]
      rcases split_gate ht hs hr h9 with h'|h'|h'|h' <;> rw [h'] <;>
        simp [show (4:Z).val=4 by decide,show (-4:Z).val=5 by decide]
    have hu : c^2*D^3 ≤ 2^87 := hh.trans (by rw [ite_eq_left h27]; split <;> decide)
    exact .inr ⟨hu,ht'⟩
  rw [ite_eq_right h27] at hh
  by_cases hd : 3 ∣ a
  · have hu : c^2*D^3 ≤ 2^95 := hh.trans (by rw [ite_eq_left hd]; split <;> decide)
    exact .inl (.inr ⟨hu,active_residue f hd he⟩)
  have hu : c^2*D^3 ≤ 2^105 := hh.trans (by rw [ite_eq_right hd]; split <;> decide)
  have h9 := right_nine h f hd
  rw [← he] at h9 h27
  have ht' : narrow t = true := by
    simp only [narrow,pval,mval]
    rcases split_exact ht hs hr h9 h27 with ⟨hp|hp,hm|hm⟩|⟨hp|hp,hm|hm⟩ <;>
      rw [hp,hm] <;> decide
  exact .inl (.inl ⟨hu,ht'⟩)

end Erdos364.Three
