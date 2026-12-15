import JSP300.SieveBatchProduct

namespace Erdos364.Sieve.Batch

theorem coverP3 : cover (P^3) 12000 = true := by
  apply List.all_eq_true.mpr
  intro d hd
  apply decide_eq_true
  have h : d ≤ 1 ∨ 1 < d.gcd P := of_decide_eq_true (List.all_eq_true.mp coverP d hd)
  by_cases hz : d=0
  · left; omega
  refine h.imp_right (fun h' => ?_)
  have hh : d.gcd P ∣ d.gcd (P^3) := Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    (dvd_trans (Nat.gcd_dvd_right _ _) (dvd_pow_self _ (by decide)))
  exact h'.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hz)) hh)

theorem gcd_square {m : ℕ} (h : Nat.Powerful m) : (m.gcd P)^2 ∣ m := by
  by_cases hm : m=0
  · rw [hm]; exact dvd_zero _
  have hg : 0 < m.gcd P := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hm)
  have hs := sf.squarefree_of_dvd (Nat.gcd_dvd_right m P)
  apply (Nat.factorization_prime_le_iff_dvd (pow_ne_zero 2 hg.ne') hm).mp
  intro p hp
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  have hsf := (Nat.squarefree_iff_factorization_le_one hg.ne').mp hs p
  by_cases hd : p ∣ m.gcd P
  · have hv := (hp.pow_dvd_iff_le_factorization hm).mp
      (powerful_iff.mp h p hp (dvd_trans hd (Nat.gcd_dvd_left _ _)))
    omega
  · simp [Nat.factorization_eq_zero_of_not_dvd hd]

def reject (m : ℕ) : Bool :=
  m % ((m.gcd P)^2) != 0 || roughReject P 12000 m || roughReject (P^3) 12000 m

theorem reject_sound (m : ℕ) (h : reject m = true) : ¬ Nat.Powerful m := by
  intro hp
  simp only [reject,Nat.mod_eq_zero_of_dvd (gcd_square hp),bne_self_eq_false,Bool.false_or,
    Bool.or_eq_true] at h
  exact h.elim (fun h' => rough_sound coverP h' hp) (fun h' => rough_sound coverP3 h' hp)

theorem certified {b : ℕ} (hb : 0 < b) (hok : scan reject b = true)
    {A X : ℤ} (ha : 0 < A) : FineRow b A X :=
  scan_sound reject_sound hb hok ha

end Erdos364.Sieve.Batch
