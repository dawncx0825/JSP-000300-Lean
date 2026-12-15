import JSP300.SieveApproxBatch

namespace Erdos364.Sieve.Approx.Band.Compact

/-- The sharper single-band gap inequality, with no square root or division. -/
def test (K L H r s : ℕ) : Bool :=
  let x := L*s^2
  let y := K*r^2
  let e := (x-y)+(y-x)
  r.gcd s == 1 && (x != y+1 || Unit.failed K r) &&
    H*e^2 < L*(2*K*r-(s^2+K))^2

theorem test_sound {K L H r s a c : ℕ}
    (ha : 0 < a) (hc : 0 < c) (he : L*c^2=K*a^2+1)
    (hb : L*c^2 ≤ H) (h : test K L H r s = true) : ¬ Triple (K*a^2) := by
  simp only [test,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at h
  let e := (L*s^2-K*r^2)+(K*r^2-L*s^2)
  have hsq : L*(e*c)^2 < L*(2*K*r-(s^2+K))^2 := by
    calc
      _ = L*c^2*e^2 := by ring
      _ ≤ H*e^2 := Nat.mul_le_mul_right _ hb
      _ < _ := h.2
  have hlt : e*c < 2*K*r-(s^2+K) := by
    by_contra! hbad
    exact hsq.not_ge (Nat.mul_le_mul_left L (Nat.pow_le_pow_left hbad 2))
  have hh : check (Unit.failed K) K L 1 c r s = true := by
    simp only [check,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,
      decide_eq_true_eq,mul_one]
    refine ⟨⟨h.1.1,?_⟩,?_⟩
    · rcases h.1.2 with hu|hu
      · exact .inl (.inl (.inl hu))
      · exact .inr hu
    · change e*c+s^2+K < _
      omega
  exact Unit.failed_sound (sound (by decide) hc le_rfl ha he hh)

/-- All non-skipped rows in this block take one fraction. The bit widths u and
v are selected independently per block and have no correctness obligations. -/
def fast (K H step u v : ℕ) (skip : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n+1, d, w =>
      if skip d then fast K H step u v skip n (d+step) w else
        test K (d^3) H (w &&& (2^u-1)) ((w >>> u) &&& (2^v-1)) &&
          fast K H step u v skip n (d+step) (w >>> (u+v))

theorem fast_sound {K H step u v n base w i a c : ℕ} {skip : ℕ → Bool}
    (hp : skips K skip) (h : fast K H step u v skip n base w = true)
    (hi : i < n) (ha : 0 < a) (hc : 0 < c)
    (he : (base+step*i)^3*c^2 = K*a^2+1) (hb : (base+step*i)^3*c^2 ≤ H) :
    ¬ Triple (K*a^2) := by
  induction n generalizing base w i with
  | zero => omega
  | succ n ih =>
    rw [fast] at h
    cases i with
    | zero =>
      simp only [mul_zero,add_zero] at he hb
      rw [hp he] at h
      rw [ite_eq_right (by decide : ¬ false=true),Bool.and_eq_true] at h
      exact test_sound ha hc he hb h.1
    | succ i =>
      have hh : base+step*(i+1) = base+step+step*i := by ring
      rw [hh] at he hb
      split at h
      · exact ih h (by omega) he hb
      · rw [Bool.and_eq_true] at h
        exact ih h.2 (by omega) he hb

/-- u = 0 selects the general stream, in which case v is its fuel budget. -/
def run (K H step width : ℕ) (skip : ℕ → Bool) : ℕ → ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, size, [] => size == 0
  | lo, size, (u,v,w)::xs =>
    let k := min width size
    let good := if u=0 then batch K H step width skip lo k [(v,w)]
      else fast K H step u v skip k (1+step*lo) w
    good && run K H step width skip (lo+k) (size-k) xs

theorem run_sound {K H step width lo size : ℕ} {skip : ℕ → Bool}
    {xs : List (ℕ × ℕ × ℕ)} (hs : 0 < step) (hp : skips K skip)
    (h : run K H step width skip lo size xs = true) : Block K H step lo size := by
  induction xs generalizing lo size with
  | nil =>
    simp only [run,beq_iff_eq] at h
    intro a c i hi
    omega
  | cons entry xs ih =>
    obtain ⟨u,v,w⟩ := entry
    simp only [run,Bool.and_eq_true] at h
    obtain ⟨h1,h2⟩ := h
    let k := min width size
    have hfirst : Block K H step lo k := by
      split at h1
      · exact batch_sound hs hp h1
      · intro a c i hi ha hc he hb
        exact fast_sound hp h1 hi ha hc he hb
    have hh : Block K H step lo (k+(size-k)) := join hfirst (ih h2)
    have hk : k + (size-k) = size := by have := min_le_right width size; unfold k; omega
    rw [← hk]
    exact @hh

#print axioms run_sound
end Erdos364.Sieve.Approx.Band.Compact
