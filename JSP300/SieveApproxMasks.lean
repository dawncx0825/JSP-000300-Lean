import JSP300.SieveApproxSkip
import Mathlib.Data.Nat.ModEq

namespace Erdos364.Sieve.Approx.Band.Masks

/-- The same table of squares works for both directions of the local test. -/
abbrev Table := List (ℕ × ℕ)

def valid (p bits : ℕ) : Bool :=
  2 ≤ p && p.minFac == p &&
    (List.range (p/2+1)).all fun i => bits.testBit ((i^2)%p)

structure Covers (p bits : ℕ) : Prop where
  prime : Nat.Prime p
  square : ∀ x : ℕ, bits.testBit (x^2%p) = true

theorem verify {p bits : ℕ} (h : valid p bits = true) : Covers p bits := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  have hp := Nat.prime_def_minFac.mpr h.1
  refine ⟨hp,fun x => ?_⟩
  let i := x%p
  have hi : i < p := Nat.mod_lt _ hp.pos
  rw [Nat.pow_mod]
  rcases le_or_gt i (p/2) with hg|hg
  · exact List.all_eq_true.mp h.2 i (List.mem_range.mpr (by omega))
  let j := p-i
  have hj : i+j=p := by unfold j; omega
  have he : j^2 % p = i^2 % p := by
    have hu : j^2+2*i*p=i^2+p^2 := by rw [← hj]; ring
    have hh := congrArg (fun y => y%p) hu
    simpa only [Nat.add_mod,Nat.mul_mod_left,pow_two,Nat.mul_mod_right,
      add_zero,Nat.mod_mod] using hh
  have hh := List.all_eq_true.mp h.2 j (List.mem_range.mpr (by omega))
  rwa [he] at hh

def Certified : Table → Prop
  | [] => True
  | (p,bits)::xs => Covers p bits ∧ Certified xs

def product (b : ℕ) : Table → ℕ
  | [] => 1
  | (p,bits)::xs =>
    if bits.testBit ((p-b%p)%p) then product b xs else p*product b xs

private theorem minus {a b c d p : ℕ} (hp : 0 < p) (hd : p ∣ d)
    (he : d^3*c^2=b^3*a^2+1) :
    (b^2*a)^2%p=(p-b%p)%p := by
  apply Nat.ModEq.add_right_cancel' b
  have hl : p ∣ (b^2*a)^2+b := by
    rw [show (b^2*a)^2+b=(b^3*a^2+1)*b by ring,← he]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_trans hd (dvd_pow_self _ (by decide : 3 ≠ 0))) _) _
  have hr : p ∣ p-b%p+b := by
    have := Nat.mod_add_div b p
    have := Nat.mod_lt b hp
    exact ⟨1+b/p,by rw [Nat.mul_add,mul_one]; omega⟩
  exact (Nat.mod_eq_zero_of_dvd hl).trans (Nat.mod_eq_zero_of_dvd hr).symm

theorem admissible_product {b : ℕ} {xs : Table} (h : Certified xs) :
    admissible (b^3) (product b xs) := by
  intro a c d he
  induction xs with
  | nil => simp [product]
  | cons x xs ih =>
    obtain ⟨p,bits⟩ := x
    rw [Certified] at h
    rw [product]
    split
    · exact ih h.2
    · rename_i hbad
      rw [Nat.coprime_mul_iff_right]
      refine ⟨Nat.Coprime.symm (h.1.prime.coprime_iff_not_dvd.mpr fun hd => ?_),ih h.2⟩
      have hh := h.1.square (b^2*a)
      rw [minus h.1.prime.pos hd he] at hh
      exact hbad hh

def test (xs : Table) (d : ℕ) : Bool :=
  xs.all fun r => r.2.testBit (d%r.1)

theorem test_sound {a b c d : ℕ} {xs : Table} (h : Certified xs)
    (hd : (xs.all fun r => b%r.1 == 0) = true) (he : d^3*c^2=b^3*a^2+1) :
    test xs d = true := by
  unfold test
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨p,bits⟩ := x
    rw [Certified] at h
    rw [List.all_cons,Bool.and_eq_true] at hd ⊢
    have hp : p ∣ b := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hd.1)
    have hk : p ∣ b^3*a^2 := dvd_mul_of_dvd_left
      (dvd_trans hp (dvd_pow_self _ (by decide : 3 ≠ 0))) _
    have hr : (c*d^2)^2%p = d%p := by
      rw [show (c*d^2)^2=d^3*c^2*d by ring,he,add_mul,one_mul,Nat.add_mod,
        Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hk d),zero_add,Nat.mod_mod]
    have hm := h.1.square (c*d^2)
    rw [hr] at hm
    exact ⟨hm,ih h.2 hd.2⟩

def skip (P b : ℕ) (xs : Table) (d : ℕ) : Bool :=
  d.gcd P != 1 || d.gcd b != 1 || !test xs d

theorem sound {P b : ℕ} {xs ys : Table} (hx : Certified xs) (hy : Certified ys)
    (hp : product b ys = P) (hd : (xs.all fun r => b%r.1 == 0) = true) :
    skips (b^3) (skip P b xs) := by
  intro a c d he
  have ha := admissible_product hy he
  rw [hp] at ha
  have hv : d ∣ b^3*a^2+1 := by
    rw [← he]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 3 ≠ 0)) _
  have hb : b ∣ b^3*a^2 := dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 3 ≠ 0)) _
  have hc := (((consecutive_coprime (b^3*a^2)).of_dvd_left hb).of_dvd_right hv).symm
  simp only [skip,ha.gcd_eq_one,hc.gcd_eq_one,test_sound hx hd he,bne_self_eq_false,
    Bool.false_or,Bool.not_true]

#print axioms sound
end Erdos364.Sieve.Approx.Band.Masks
