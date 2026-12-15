import JSP300.SieveFine

namespace Erdos364.Sieve.Batch
open Erdos364.Lattice Zsqrtd

private theorem norm_power {D : ℤ} (z : Zsqrtd D) (k : ℕ) : (z^k).norm = z.norm^k :=
  map_pow Zsqrtd.normMonoidHom z k

/-- The real coordinate and the norm determine the center up to an integral square.
No squarefree assumption is needed here. -/
theorem recover {b c d n : ℕ} {A X : ℤ} (ha : 0 < A) (hb : 0 < b)
    (hp : HasPair A (⟨X,1⟩ : Zsqrtd (-(b:ℤ))) c d)
    (hn : c^2*d^3 = n+1) (hdiv : b^3 ∣ n) : ∃ a : ℕ, n = a^2*b^3 := by
  obtain ⟨t,s,_,_,ht,hs,hr⟩ := hp
  obtain ⟨q,rfl⟩ := hdiv
  have hn' : (c:ℤ)^2*(d:ℤ)^3 = (b:ℤ)^3*q+1 := by exact_mod_cast hn
  have he : (t^2*s^3).norm = A^12*((b:ℤ)^3*q+1) := by
    rw [norm_mul,norm_power,norm_power,ht,hs,← hn']
    ring
  rw [norm_def,hr] at he
  have he' : (t^2*s^3).im^2 = (A^6*(b:ℤ))^2*q := by
    apply mul_left_cancel₀ (by positivity : (b:ℤ) ≠ 0)
    linear_combination he
  have he'' : (t^2*s^3).im.natAbs^2 = (A.natAbs^6*b)^2*q := by
    simpa only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] using
      congrArg Int.natAbs he'
  have hv : (A.natAbs^6*b)^2 ∣ (t^2*s^3).im.natAbs^2 := ⟨q,he''⟩
  obtain ⟨a,heq⟩ := (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp hv
  rw [heq,mul_pow] at he''
  have hpos : 0 < A.natAbs := Int.natAbs_pos.mpr ha.ne'
  have ha' : a^2 = q := Nat.eq_of_mul_eq_mul_left (by positivity) he''
  exact ⟨a,by rw [ha',mul_comm]⟩

private theorem next_powerful (c d : ℕ) : Nat.Powerful (c^2*d^3) := by
  apply powerful_iff.mpr
  intro p hp hd
  rcases hp.dvd_mul.mp hd with h|h
  · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) _) _
  · exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 2)
      (pow_dvd_pow d (by decide : 2≤3))) _

def scan (reject : ℕ → Bool) (b : ℕ) : Bool :=
  (List.range (((limit b-1)/b^3).sqrt+1)).all fun a =>
    a == 0 || (a^2*b^3)%4 != 0 || reject (a^2*b^3+1)

theorem scan_sound {reject : ℕ → Bool}
    (hr : ∀ m, reject m = true → ¬ Nat.Powerful m)
    {b : ℕ} (hb : 0 < b) (hok : scan reject b = true)
    {A X : ℤ} (ha : 0 < A) : FineRow b A X := by
  intro c d hc hd hl hp
  unfold allowed
  dsimp only
  split
  · rename_i h
    have hn : c^2*d^3 = (c^2*d^3-1)+1 := by omega
    obtain ⟨a,he⟩ := recover ha hb hp hn h.2.2
    rw [he] at hn h
    have hcut : a ≤ ((limit b-1)/b^3).sqrt := by
      rw [Nat.le_sqrt,Nat.le_div_iff_mul_le (by positivity)]
      simp only [← sq]; omega
    have hh := List.all_eq_true.mp hok a (List.mem_range.mpr (Nat.lt_succ_of_le hcut))
    have hz : a ≠ 0 := by intro hz; subst a; simp at h
    have hx : reject (a^2*b^3+1) = true := by
      simpa [hz,Nat.mod_eq_zero_of_dvd h.2.1] using hh
    exact False.elim (hr _ hx (by rw [← hn]; exact next_powerful c d))
  · rfl

end Erdos364.Sieve.Batch
