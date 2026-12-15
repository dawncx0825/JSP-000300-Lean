import JSP300.SieveApproxBand
import JSP300.SieveApproxSkip

namespace Erdos364.Sieve.Approx.Band

/-- A suggested endpoint for the current interval. The strict inequality in
check is still verified even in the case of truncated subtraction or e = 0. -/
def endpoint (K L m r s : ℕ) : ℕ :=
  let e := (L*s^2-K*r^2)+(K*r^2-L*s^2)
  (2*K*r*m - (s^2+K+1)) / (e*m)

/-- A sequence of fractions for successive bands of successive rows.
The step size and row limits are checked externally in the theorem statement. -/
def stream (ok : ℕ → Bool) (K H step top : ℕ) (skip : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, base, _, _ => top < base
  | n+1, base, m, w =>
      if skip base then stream ok K H step top skip n (base+step) 1 w else
      let r := w % 2^64
      let s := w / 2^64 % 2^64
      let L := base^3
      let M := endpoint K L m r s
      check ok K L m M r s &&
        if H < L*(M+1)^2 then
          stream ok K H step top skip n (base+step) 1 (w / 2^128)
        else
          stream ok K H step top skip n base (M+1) (w / 2^128)

theorem stream_sound {ok : ℕ → Bool} {K H step top n base m w i a c : ℕ} {skip : ℕ → Bool}
    (hp : skips K skip) (h : stream ok K H step top skip n base m w = true)
    (hi : base+step*i ≤ top) (hm : 0 < m) (hl : i = 0 → m ≤ c)
    (ha : 0 < a) (hc : 0 < c) (he : (base+step*i)^3*c^2 = K*a^2+1)
    (hb : (base+step*i)^3*c^2 ≤ H) : ok a = true := by
  induction n generalizing base m w i with
  | zero => simp only [stream,decide_eq_true_eq] at h; omega
  | succ n ih =>
    let r := w % 2^64
    let s := w / 2^64 % 2^64
    let M := endpoint K (base^3) m r s
    rw [stream] at h
    by_cases hskip : (skip base) = true
    · rw [ite_eq_left hskip] at h
      cases i with
      | zero =>
        simp only [mul_zero,add_zero] at he
        exact (Bool.false_ne_true ((hp he).symm.trans hskip)).elim
      | succ i =>
        have hh : base+step*(i+1) = base+step+step*i := by ring
        rw [hh] at he hb hi
        exact ih h hi (by decide) (fun _ => hc) he hb
    rw [ite_eq_right hskip,Bool.and_eq_true] at h
    obtain ⟨hcheck,h⟩ := h
    by_cases hfin : H < base^3*(M+1)^2
    · rw [ite_eq_left hfin] at h
      cases i with
      | zero =>
        simp only [mul_zero,add_zero] at he hb
        have hu : c ≤ M := by
          by_contra! hg
          exact hfin.not_ge ((Nat.mul_le_mul_left (base^3) (Nat.pow_le_pow_left hg 2)).trans hb)
        exact sound hm (hl rfl) hu ha he hcheck
      | succ i =>
        have hh : base+step*(i+1) = base+step+step*i := by ring
        rw [hh] at he hb hi
        exact ih h hi (by decide) (fun _ => hc) he hb
    · rw [ite_eq_right hfin] at h
      by_cases hd : i=0 ∧ c ≤ M
      · obtain ⟨rfl,hu⟩ := hd
        simp only [mul_zero,add_zero] at he hb
        exact sound hm (hl rfl) hu ha he hcheck
      · exact ih h hi (by omega) (fun hz => show M+1 ≤ c by omega) he hb

#print axioms stream_sound
end Erdos364.Sieve.Approx.Band
