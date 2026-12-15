import JSP300.SieveApprox

namespace Erdos364.Sieve.Approx.Band

/-- A certificate for a closed interval m ≤ c ≤ M. A true Pell solution may
be discharged separately using a test for the proposed value of a. -/
def check (ok : ℕ → Bool) (K L m M r s : ℕ) : Bool :=
  let x := L*s^2
  let y := K*r^2
  let e := (x-y)+(y-x)
  r.gcd s == 1 && (x != y+1 || s < m || M < s || ok r) &&
    e*M*m+s^2+K < 2*K*r*m

private theorem sharp {x y : ℕ} (h : x < y) : x^2+2*y ≤ y^2+1 := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_le x |>.trans_lt h))
  nlinarith [Nat.pow_le_pow_left (Nat.le_of_lt_succ h) 2]

theorem determinant {K L r s m M a c : ℕ}
    (hm : 0 < m) (hl : m ≤ c) (hu : c ≤ M)
    (he : L*c^2=K*a^2+1)
    (ht : ((L*s^2-K*r^2)+(K*r^2-L*s^2))*M*m+s^2+K < 2*K*r*m) :
    a*s=r*c := by
  let e := (L*s^2-K*r^2)+(K*r^2-L*s^2)
  have hlim : e*c^2+s^2+K < 2*K*(r*c) := by
    apply lt_of_mul_lt_mul_right _ hm.le
    have hh := Nat.mul_lt_mul_of_pos_right ht (hm.trans_le hl)
    have hb := Nat.mul_le_mul_left (e*c*m) hu
    have hd := Nat.mul_le_mul_left (s^2+K) hl
    change e*M*m+s^2+K < _ at ht
    change (e*M*m+s^2+K)*c < _ at hh
    linarith only [hh,hb,hd]
  have hid : K*(a*s)^2+s^2 = L*s^2*c^2 := by
    calc
      _ = (K*a^2+1)*s^2 := by ring
      _ = _ := by rw [← he]; ring
  have hnear : K*(r*c)^2 = K*r^2*c^2 := by ring
  have h1 := Nat.mul_le_mul_right (c^2) (show L*s^2 ≤ K*r^2+e by unfold e; omega)
  have h2 := Nat.mul_le_mul_right (c^2) (show K*r^2 ≤ L*s^2+e by unfold e; omega)
  rcases lt_trichotomy (a*s) (r*c) with h|h|h
  · have hh := Nat.mul_le_mul_left K (sharp h)
    linarith only [hh,hlim,hnear,hid,h2]
  · exact h
  · have hh := Nat.mul_le_mul_left K (sharp h)
    have hle := Nat.mul_le_mul_left (2*K) h.le
    linarith only [hh,hlim,hnear,hid,h1,hle,Nat.zero_le (s^2)]

theorem sound {ok : ℕ → Bool} {K L r s m M a c : ℕ}
    (hm : 0 < m) (hl : m ≤ c) (hu : c ≤ M)
    (ha : 0 < a) (he : L*c^2=K*a^2+1)
    (h : check ok K L m M r s = true) : ok a = true := by
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at h
  have hdet := determinant hm hl hu he h.2
  have hc' : c ∣ K*a^2+1 := by
    rw [← he]
    exact dvd_mul_of_dvd_right (dvd_pow_self c (by decide : 2 ≠ 0)) _
  have ha' : a ∣ K*a^2 := dvd_mul_of_dvd_right (dvd_pow_self a (by decide : 2 ≠ 0)) _
  have hcop := ((consecutive_coprime (K*a^2)).of_dvd_left ha').of_dvd_right hc'
  have hrs : r.Coprime s := h.1.1
  have hr : r ∣ a := hrs.dvd_of_dvd_mul_right (by rw [hdet]; exact dvd_mul_right _ _)
  have hx : a ∣ r := hcop.dvd_of_dvd_mul_right (by rw [← hdet]; exact dvd_mul_right _ _)
  have har := Nat.dvd_antisymm hx hr
  subst r
  have hsc := Nat.eq_of_mul_eq_mul_left ha hdet
  subst s
  rcases h.1.2 with ((hn|hn)|hn)|hn
  · exact (hn he).elim
  · exact (hl.not_gt hn).elim
  · exact (hu.not_gt hn).elim
  · exact hn

def chain (ok : ℕ → Bool) (K L top : ℕ) : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | m, [] => top < m
  | m, (M,r,s)::xs =>
      check ok K L m M r s && chain ok K L top (M+1) xs

theorem chain_sound {ok : ℕ → Bool} {K L m top a c : ℕ} {xs : List (ℕ × ℕ × ℕ)}
    (hm : 0 < m) (hl : m ≤ c) (hu : c ≤ top)
    (ha : 0 < a) (he : L*c^2=K*a^2+1)
    (h : chain ok K L top m xs = true) : ok a = true := by
  induction xs generalizing m with
  | nil => simp only [chain,decide_eq_true_eq] at h; omega
  | cons x xs ih =>
    obtain ⟨M,r,s⟩ := x
    rw [chain,Bool.and_eq_true] at h
    rcases le_or_gt c M with h'|h'
    · exact sound hm hl h' ha he h.1
    · exact ih (by omega) h' h.2

#print axioms chain_sound
end Erdos364.Sieve.Approx.Band
