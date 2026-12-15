import JSP300.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Erdos364.Sieve.PQA

def form (A P C j k : ℤ) : ℤ := A*j^2 + 2*P*j*k - C*k^2

/-- At a jump across a positive endpoint, the only possibilities in the
discarded region for target ±2 are the endpoint and the first mediant. -/
theorem region {A P C j k r : ℤ} (ha : 0 < A) (hc : 0 < C)
    (hj : 0 < j) (hk : 0 < k) (hr : 0 < r) (hv : 0 < form A P C 1 r)
    (he : form A P C j k = 2 ∨ form A P C j k = -2) :
    r*j < k ∨ (form A P C j k = 2 ∧ j=1 ∧ (k=r ∨ k=1)) := by
  have hV : 1 ≤ form A P C 1 r := hv
  have hid : r*form A P C j k =
      k*j*form A P C 1 r + (r*j-k)*(A*j+C*r*k) := by unfold form; ring
  rcases lt_or_ge (r*j) k with h|h
  · exact .inl h
  have h1 : k*j ≤ k*j*form A P C 1 r := by
    simpa using mul_le_mul_of_nonneg_left hV (show 0 ≤ k*j by positivity)
  have h2 : 2 ≤ A*j+C*r*k := by
    have : 0 < A*j := by positivity
    have : 0 < C*r*k := by positivity
    omega
  have h3 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr h)
  have h4 : 0 < k*j := by positivity
  have hpos : form A P C j k = 2 := he.resolve_right (by intro e; rw [e] at hid; linarith)
  rw [hpos] at hid
  have hj1 : j=1 := by
    by_contra! hn
    have h5 := mul_le_mul_of_nonneg_left (show 2 ≤ j by omega) hk.le
    have h6 := mul_le_mul_of_nonneg_left (show 2 ≤ j by omega) hr.le
    linarith
  subst j
  refine .inr ⟨hpos,rfl,?_⟩
  by_contra! hbad
  have h5 : 1+r*k ≤ A*1+C*r*k := by
    have : r*k ≤ C*r*k := by
      simpa only [one_mul,mul_assoc] using
        mul_le_mul_of_nonneg_right (show 1 ≤ C from hc) (show 0 ≤ r*k by positivity)
    omega
  have h6 := mul_le_mul_of_nonneg_left h5 (sub_nonneg.mpr h)
  have h7 : r*k ≤ (r*1-k)*(r*k) := by
    simpa using mul_le_mul_of_nonneg_right (show 1 ≤ r*1-k by omega)
      (show 0 ≤ r*k by positivity)
  have h8 := mul_le_mul_of_nonneg_left (show 2 ≤ k by omega) hr.le
  linarith

/-- R is a hint for the square root of the discriminant divided by two.
Its only role is to propose an integer jump. -/
def run (R M : ℕ) (ok : ℕ → Bool) : ℕ → Bool → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _ => false
  | fuel+1, pos, A, P, C, x, y =>
    if M < x+y then true else
      let r := (P+R)/C
      let U := A+2*P*r-C*r^2
      0 < r && P ≤ C*r && 0 < U &&
        (!pos || ((U != 2 || M < x+r*y || ok (x+r*y)) &&
          (A+2*P != C+2 || ok (x+y)))) &&
        run R M ok fuel (!pos) C (C*r-P) U y (x+r*y)

private theorem reflect_form {A P C j k r : ℕ}
    (hb : P ≤ C*r) (hu : 0 < A+2*P*r-C*r^2) :
    form C (↑(C*r-P : ℕ)) (↑(A+2*P*r-C*r^2 : ℕ)) k j =
      -form A P C j (↑(r*j+k : ℕ)) := by
  rw [Nat.cast_sub hb,Nat.cast_sub (by omega : C*r^2 ≤ A+2*P*r)]
  unfold form
  push_cast
  ring

theorem sound {R M : ℕ} {ok : ℕ → Bool} (fuel : ℕ)
    {pos : Bool} {A P C x y j k : ℕ}
    (ha : 0 < A) (hc : 0 < C) (hj : 0 < j) (hk : 0 < k)
    (he : form A P C j k = if pos then 2 else -2)
    (hm : x*j+y*k ≤ M) (hv : run R M ok fuel pos A P C x y = true) :
    ok (x*j+y*k) = true := by
  induction fuel generalizing pos A P C x y j k with
  | zero => simp [run] at hv
  | succ fuel ih =>
    have hb : x+y ≤ M := by
      exact (Nat.add_le_add (Nat.le_mul_of_pos_right x hj) (Nat.le_mul_of_pos_right y hk)).trans hm
    rw [run,ite_eq_right hb.not_gt] at hv
    let r := (P+R)/C
    let U := A+2*P*r-C*r^2
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hv
    obtain ⟨⟨⟨⟨hr,hp⟩,hu⟩,hcheck⟩,hrec⟩ := hv
    change 0 < U at hu
    have hU : form A P C 1 r = U := by
      unfold form U
      rw [Nat.cast_sub (show C*r^2 ≤ A+2*P*r by unfold U at hu; omega)]
      push_cast
      ring
    have hlim : form A P C j k = 2 ∨ form A P C j k = -2 := by
      rw [he]; cases pos <;> simp
    rcases region (by exact_mod_cast ha) (by exact_mod_cast hc)
      (by exact_mod_cast hj) (by exact_mod_cast hk) (by exact_mod_cast hr)
      (show 0 < form A P C 1 r by rw [hU]; positivity) hlim with h|⟨he2,hj1,hk1⟩
    · have hh : r*j < k := by exact_mod_cast h
      obtain ⟨l,hl,he'⟩ : ∃ l : ℕ, 0 < l ∧ k=r*j+l := ⟨k-r*j,by omega,by omega⟩
      subst k
      have e : x*j+y*(r*j+l) = y*l+(x+r*y)*j := by ring
      rw [e] at hm ⊢
      refine ih hc hu hl hj ?_ hm hrec
      rw [reflect_form hp hu,he]
      cases pos <;> simp
    · have hs : pos = true := by cases pos <;> simp_all
      have hj' : j=1 := by exact_mod_cast hj1
      subst pos j
      simp only [Bool.not_true,Bool.false_or,Bool.and_eq_true,Bool.or_eq_true,
        bne_iff_ne,decide_eq_true_eq] at hcheck
      rcases hk1 with hk1|hk1
      · have hk' : k=r := by exact_mod_cast hk1
        subst k
        have htwo : U=2 := by
          have : (U:ℤ)=2 := by rw [← hU]; exact he2
          exact_mod_cast this
        have hm' : x+r*y ≤ M := by simpa only [mul_one,mul_comm r y] using hm
        have hh : ok (x+r*y) = true :=
          hcheck.1.resolve_left (by change ¬ (U ≠ 2 ∨ M < x+r*y); omega)
        simpa only [mul_one,mul_comm r y] using hh
      · have hk' : k=1 := by exact_mod_cast hk1
        subst k
        have htwo : A+2*P=C+2 := by
          simp only [form,Nat.cast_one,one_pow,mul_one] at he2
          omega
        simpa only [mul_one] using hcheck.2.resolve_left (not_not.mpr htwo)

end Erdos364.Sieve.PQA
