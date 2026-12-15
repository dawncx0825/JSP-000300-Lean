import JSP300.Basic

namespace Erdos364.Sieve.Approx.Band

def admissible (K P : ℕ) : Prop :=
  ∀ {a c d : ℕ}, d^3*c^2=K*a^2+1 → d.Coprime P

def noRoot (K p : ℕ) : Bool :=
  2 ≤ p && p.minFac == p && (List.range p).all fun i => (K*i^2+1)%p != 0

theorem noRoot_sound {K p : ℕ} (h : noRoot K p = true) : admissible K p := by
  simp only [noRoot,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  have hp := Nat.prime_def_minFac.mpr h.1
  intro a c d he
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have hh : (K*(a%p)^2+1)%p ≠ 0 := bne_iff_ne.mp
    (List.all_eq_true.mp h.2 _ (List.mem_range.mpr (Nat.mod_lt a hp.pos)))
  have hz : p ∣ K*a^2+1 := by
    rw [← he]
    exact dvd_mul_of_dvd_left (dvd_trans hd (dvd_pow_self _ (by decide : 3 ≠ 0))) _
  apply hh
  rw [Nat.add_mod,Nat.mul_mod,← Nat.pow_mod,← Nat.mul_mod,← Nat.add_mod]
  exact Nat.mod_eq_zero_of_dvd hz

theorem admissible_prod {K : ℕ} {ps : List ℕ} (h : ps.all (noRoot K) = true) :
    admissible K ps.prod := by
  intro a c d he
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    rw [List.prod_cons,Nat.coprime_mul_iff_right]
    exact ⟨noRoot_sound h.1 he,ih h.2⟩

def skips (K : ℕ) (skip : ℕ → Bool) : Prop :=
  ∀ {a c d : ℕ}, d^3*c^2=K*a^2+1 → skip d = false

def bad (P b bits d : ℕ) : Bool :=
  d.gcd P != 1 || !(bits.testBit (d%b)) || d.gcd b != 1

def mask (b bits : ℕ) : Bool := (List.range b).all fun i => bits.testBit (i^2%b)

theorem bad_sound {P b bits : ℕ} (hp : admissible (b^3) P) (hb : 0 < b)
    (hm : mask b bits = true) : skips (b^3) (bad P b bits) := by
  intro a c d he
  have hd : d ∣ b^3*a^2+1 := by
    rw [← he]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 3 ≠ 0)) _
  have hb' : b ∣ b^3*a^2 := dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 3 ≠ 0)) _
  have hc := (((consecutive_coprime (b^3*a^2)).of_dvd_left hb').of_dvd_right hd).symm
  have hr : (c*d^2)^2%b = d%b := by
    rw [show (c*d^2)^2=d^3*c^2*d by ring,he,add_mul,one_mul,Nat.add_mod,
      Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hb' d),zero_add,Nat.mod_mod]
  unfold mask at hm
  have h := List.all_eq_true.mp hm (c*d^2%b) (List.mem_range.mpr (Nat.mod_lt _ hb))
  rw [← Nat.pow_mod,hr] at h
  simp only [bad,(hp he).gcd_eq_one,h,hc.gcd_eq_one,bne_self_eq_false,
    Bool.not_true,Bool.false_or]

end Erdos364.Sieve.Approx.Band
