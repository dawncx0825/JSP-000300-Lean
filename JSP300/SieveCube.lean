import JSP300.Reduction

namespace Erdos364.Sieve
open Nat

private lemma divisor {q r k l : ℕ} (hp : Powerful (q*r))
    (he : r+k*q = l*q+3) (h3 : ¬3 ∣ q) : Powerful q := by
  apply powerful_iff.mpr
  intro p hprime hq
  have hnr : ¬ p ∣ r := by
    intro hd
    have h := dvd_add hd (dvd_mul_of_dvd_right hq k)
    rw [he] at h
    have h' : p ∣ 3 := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hq l)).mpr h
    have : p = 3 := (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_three).mp h'
    exact h3 (this ▸ hq)
  have hpr := (hprime.coprime_iff_not_dvd.mpr hnr).pow_left 2
  exact hpr.dvd_of_dvd_mul_right (powerful_iff.mp hp p hprime (dvd_mul_of_dvd_left hq _))

theorem cube_neighbor {b : ℕ} (ht : Triple (b^3)) :
    (¬3 ∣ b+1 ∧ Powerful (b+1)) ∨ (3 ∣ b+1 ∧ Powerful (b-1)) := by
  have hb : 1 < b := by
    by_contra! hh
    exact ht.big.not_ge (by simpa using Nat.pow_le_pow_left hh 3)
  by_cases h3 : 3 ∣ b+1
  · right
    refine ⟨h3,?_⟩
    obtain ⟨x,rfl⟩ : ∃ x, b=x+1 := ⟨b-1,by omega⟩
    rw [Nat.add_sub_cancel]
    have hq : (x+1)^3-1 = x*(x^2+3*x+3) := by
      rw [show (x+1)^3 = x*(x^2+3*x+3)+1 by ring,Nat.add_sub_cancel]
    apply divisor (r:=x^2+3*x+3) (k:=0) (l:=x+3)
    · rw [← hq]; exact ht.left
    · ring
    · omega
  · left
    refine ⟨h3,?_⟩
    obtain ⟨x,rfl⟩ : ∃ x, b=x+1 := ⟨b-1,by omega⟩
    apply divisor (r:=x^2+x+1) (k:=3) (l:=x+1+1) _ _ h3
    · rw [show (x+1+1)*(x^2+x+1) = (x+1)^3+1 by ring]
      exact ht.right
    · ring

theorem parity {b : ℕ} (ht : Triple (b^3)) (hs : Squarefree b) : b%4=2 := by
  have hd : 2 ∣ b := Nat.prime_two.dvd_of_dvd_pow (dvd_trans (by decide : 2 ∣ 4) ht.four)
  have hn : ¬4 ∣ b := by
    intro h
    have := hs 2 h
    exact Nat.prime_two.not_isUnit this
  omega

private def primes : List ℕ := [7,13,19,11,37,5,31,17,61,127,29,43,73,79,113,137,151,443,733,2251,2777,27361]

private theorem primes_ok : ∀ p ∈ primes, p.Prime := by
  have h : primes.all (fun p => decide (2 ≤ p ∧ p.minFac=p)) = true := by decide +kernel
  intro p hp
  exact Nat.prime_def_minFac.mpr (of_decide_eq_true (List.all_eq_true.mp h p hp))

private def reject (b : ℕ) : Bool :=
  b % 4 != 2 || primes.any fun p =>
    let n := b^3
    decide ((p ∣ n-1 ∧ ¬p^2 ∣ n-1) ∨ (p ∣ n+1 ∧ ¬p^2 ∣ n+1))

private lemma reject_sound {b : ℕ} (h : reject b = true)
    (ht : Triple (b^3)) (hs : Squarefree b) : False := by
  simp only [reject,parity ht hs,bne_self_eq_false,Bool.false_or,List.any_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨p,hp,h⟩ := h
  rcases h with h|h
  · exact obstruction (primes_ok p hp) h.1 h.2 ht.left
  · exact obstruction (primes_ok p hp) h.1 h.2 ht.right

private def cell (q : ℕ) : Bool :=
  (q % 3 == 0 || reject (q-1)) && ((q+2)%3 != 0 || reject (q+1))

private def run : Bool :=
  (List.range 81).all fun v =>
    v == 0 || (List.range (((2^19+1)/v^3).sqrt + 1)).all fun u =>
      u == 0 || cell (u^2*v^3)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem run_ok : run = true := by decide +kernel

private theorem check {q : ℕ} (hq : q.Powerful) (hp : 0 < q)
    (hlim : q ≤ 2^19+1) : cell q = true := by
  obtain ⟨u,v,h⟩ := decompose hp hq
  have hv : v < 81 := by
    by_contra! hbad
    have h1 : 81^3 ≤ v^3 := Nat.pow_le_pow_left hbad _
    have h2 : v^3 ≤ q := by rw [h.eq]; exact Nat.le_mul_of_pos_left _ (by have := h.apos; positivity)
    omega
  have hu : u ≤ ((2^19+1)/v^3).sqrt := by
    rw [Nat.le_sqrt,Nat.le_div_iff_mul_le (pow_pos h.bpos _),←sq,←h.eq]
    exact hlim
  have hh := List.all_eq_true.mp run_ok v (List.mem_range.mpr hv)
  rw [Bool.or_eq_true] at hh
  have hr := hh.resolve_left (by simp [h.bpos.ne'])
  have hx := List.all_eq_true.mp hr u (List.mem_range.mpr (Nat.lt_succ_of_le hu))
  simpa [h.apos.ne',h.eq] using hx

theorem no_cube {b : ℕ} (hb : b ≤ 2^19) (hs : Squarefree b) : ¬ Triple (b^3) := by
  intro ht
  have h2 := parity ht hs
  rcases cube_neighbor ht with ⟨h3,hp⟩|⟨h3,hp⟩
  · have h := check hp (by omega) (by omega)
    have hn : (b+1)%3 ≠ 0 := by omega
    apply reject_sound _ ht hs
    simp only [cell,Bool.and_eq_true] at h
    simpa [hn] using h.1
  · have h := check hp (by omega) (by omega)
    have hn : (b-1+2)%3 = 0 := by omega
    apply reject_sound _ ht hs
    simp only [cell,Bool.and_eq_true] at h
    simpa [hn,show b-1+1=b by omega] using h.2

theorem stronger_cap {n a b : ℕ} (ht : Triple n) (f : Rep n a b)
    (hl : n*b^3 ≤ 2^114) : 2 ≤ a ∧ b ≤ 416127 := by
  have hh : a*b^3 ≤ 2^57 := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [← pow_mul,show 57*2=114 by rfl]
    exact (show (a*b^3)^2 = n*b^3 by rw [f.eq]; ring).le.trans hl
  have ha : 2 ≤ a := by
    by_contra! hbad
    have he : a=1 := by have := f.apos; omega
    rw [he,one_mul] at hh
    have hlim := (Nat.pow_le_pow_iff_left (show 3 ≠ 0 by decide)).mp
      (show b^3 ≤ (2^19)^3 by exact hh)
    apply no_cube hlim f.sf
    simpa [f.eq,he] using ht
  refine ⟨ha,?_⟩
  by_contra! hbad
  exact (by decide : ¬ 2*416128^3 ≤ (2:ℕ)^57)
    ((Nat.mul_le_mul ha (Nat.pow_le_pow_left hbad _)).trans hh)

end Erdos364.Sieve
