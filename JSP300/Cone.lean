import JSP300.Reduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Erdos364.Cone

/-- The middle coefficient includes the factor two. -/
def form (A B C j k : ℤ) := A*j^2 + B*j*k + C*k^2

private theorem right_region {A B C j k r : ℤ}
    (ha : 0 < A) (hc : C < 0) (hj : 0 < j) (hk : 0 < k) (hr : 0 < r)
    (hv : 0 < form A B C 1 r) (he : form A B C j k = 1) :
    r*j < k ∨ (j = 1 ∧ k = r ∧ form A B C 1 r = 1) := by
  have hA : 1 ≤ A := ha
  have hC : 1 ≤ -C := by omega
  have hV : 1 ≤ form A B C 1 r := hv
  have e : r = k*j*form A B C 1 r + (r*j-k)*(A*j-C*r*k) := by
    calc
      _ = r * form A B C j k := by rw [he, mul_one]
      _ = _ := by unfold form; ring
  by_cases h : r*j < k
  · exact .inl h
  right
  have h1 : k ≤ k*j*form A B C 1 r := by
    exact le_trans (by simpa using (mul_le_mul_of_nonneg_left (show 1 ≤ j from hj) hk.le))
      (by simpa using (mul_le_mul_of_nonneg_left hV (show 0 ≤ k*j by positivity)))
  have h2 : 2 ≤ A*j-C*r*k := by
    have h₁ : 0 < A*j := by positivity
    have h₂ : 0 < (-C)*r*k := by positivity
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ r*j-k by omega)
  have h4 : r ≤ r*j := by simpa using mul_le_mul_of_nonneg_left (show 1 ≤ j from hj) hr.le
  have heq : r*j = r := by linarith
  have hj1 : j = 1 := mul_left_cancel₀ hr.ne' (heq.trans (mul_one r).symm)
  have hk1 : k = r := by linarith
  exact ⟨hj1, hk1, by simpa [hj1,hk1] using he⟩

private theorem left_region {A B C j k r : ℤ}
    (ha : 0 < A) (hc : C < 0) (hj : 0 < j) (hk : 0 < k) (hr : 0 < r)
    (hv : form A B C r 1 < 0) (he : form A B C j k = 1) : r*k < j := by
  have e : r = j*k*form A B C r 1 + (r*k-j)*(C*k-A*r*j) := by
    calc
      _ = r * form A B C j k := by rw [he, mul_one]
      _ = _ := by unfold form; ring
  by_contra! h
  have h1 := mul_neg_of_pos_of_neg (show 0 < j*k by positivity) hv
  have h2 := sub_neg.mpr (lt_trans (mul_neg_of_neg_of_pos hc hk)
    (show 0 < A*r*j by positivity))
  have h3 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) h2.le
  linarith only [e, hr, h1, h3]

/-- Jumps in the Stern–Brocot path. Only the positive endpoint can contribute.
The terminal test bounds the coefficient a = x*j + y*k. -/
def verify (M : ℕ) (ok : ℕ → Bool) :
    List ℕ → ℤ → ℤ → ℤ → ℕ → ℕ → Bool
  | [], A, B, C, x, y => decide (M < x+y) || (form A B C 1 1 == 0)
  | r::rs, A, B, C, x, y =>
    let v := form A B C 1 r
    let w := form A B C r 1
    decide (0 < r) &&
      (if 0 < v then
        (v != 1 || decide (M < x+r*y) || ok (x+r*y)) && verify M ok rs v (B+2*C*r) C (x+r*y) y
      else decide (w < 0) && verify M ok rs A (B+2*A*r) w x (y+r*x))

private theorem diagonal {A B C j k : ℤ} (ha : 0 < A) (hc : C < 0)
    (hj : 0 < j) (hk : 0 < k) (hz : form A B C 1 1 = 0)
    (he : form A B C j k = 1) : False := by
  have heq : (j-k)*(A*j-C*k) = 1 := by
    unfold form at hz he
    have : B = -A-C := by linarith
    rw [this] at he
    linarith
  have h : 2 ≤ A*j-C*k := by
    have h1 : 0 < A*j := by positivity
    have h2 := mul_neg_of_neg_of_pos hc hk
    omega
  rcases le_or_gt j k with h'|h'
  · have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h') (by omega : 0 ≤ A*j-C*k)
    omega
  · have := mul_le_mul_of_nonneg_right (show 1 ≤ j-k by omega) (by omega : 0 ≤ A*j-C*k)
    linarith

private theorem gap {m n : ℕ} (h : m < n) : ∃ l : ℕ, 0 < l ∧ n = m+l :=
  ⟨n-m, by omega, by omega⟩

theorem sound {M : ℕ} {ok : ℕ → Bool} (rs : List ℕ)
    {A B C : ℤ} {x y j k : ℕ} (ha : 0 < A) (hc : C < 0)
    (hj : 0 < j) (hk : 0 < k) (he : form A B C j k = 1)
    (hm : x*j+y*k ≤ M) (hv : verify M ok rs A B C x y = true) :
    ok (x*j+y*k) = true := by
  have hj' : 0 < (j:ℤ) := by exact_mod_cast hj
  have hk' : 0 < (k:ℤ) := by exact_mod_cast hk
  induction rs generalizing A B C x y j k with
  | nil =>
    simp only [verify, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
    rcases hv with h|h
    · have h1 := Nat.le_mul_of_pos_right x hj
      have h2 := Nat.le_mul_of_pos_right y hk
      omega
    · exact (diagonal ha hc hj' hk' h he).elim
  | cons r rs ih =>
    simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨hr,hv⟩ := hv
    have hr' : 0 < (r:ℤ) := by exact_mod_cast hr
    split at hv
    · rename_i hpos
      obtain ⟨ht,hs⟩ := Bool.and_eq_true_iff.mp hv
      rcases right_region ha hc hj' hk' hr' hpos he with h|⟨h1,h2,he1⟩
      · have hh : r*j < k := by exact_mod_cast h
        obtain ⟨l,hl,rfl⟩ := gap hh
        have e : x*j+y*(r*j+l) = (x+r*y)*j+y*l := by ring
        rw [e] at hm ⊢
        refine ih hpos hc hj hl ?_ hm hs hj' (by exact_mod_cast hl)
        push_cast at he
        unfold form at he ⊢
        linarith only [he]
      · have ej : j = 1 := by exact_mod_cast h1
        have ek : k = r := by exact_mod_cast h2
        have hM : ¬ M < x+r*y := Nat.not_lt.mpr (by simpa [ej,ek,mul_comm y r] using hm)
        simpa [ej,ek,mul_comm y r] using
          (show ok (x+r*y) = true by simpa [he1,hM] using ht)
    · obtain ⟨hw,hs⟩ := Bool.and_eq_true_iff.mp hv
      have hneg := of_decide_eq_true hw
      have hh : r*k < j := by exact_mod_cast left_region ha hc hj' hk' hr' hneg he
      obtain ⟨l,hl,rfl⟩ := gap hh
      have e : x*(r*k+l)+y*k = x*l+(y+r*x)*k := by ring
      rw [e] at hm ⊢
      refine ih ha hneg hl hk ?_ hm hs (by exact_mod_cast hl) hk'
      push_cast at he
      unfold form at he ⊢
      linarith only [he]

def accept (b a : ℕ) : Bool :=
  let n := a^2*b^3
  n%4 != 0 || candidateCenters.contains n

def check (b d : ℕ) (rs : List ℕ) : Bool :=
  verify (2^57 / b^3) (accept b) rs ((d:ℤ)^3) 0 (-((b:ℤ)^3)) 0 1

theorem covered {n a b c d : ℕ} (s : Search n a b c d) (rs : List ℕ)
    (h : check b d rs = true) : n ∈ candidateCenters := by
  have hb := s.center.bpos
  have hd := s.next.bpos
  have e : form ((d:ℤ)^3) 0 (-((b:ℤ)^3)) c a = 1 := by
    have h1 : (n:ℤ) = a^2*(b:ℤ)^3 := by exact_mod_cast s.center.eq
    have h2 : (n:ℤ)+1 = (c:ℤ)^2*(d:ℤ)^3 := by exact_mod_cast s.next.eq
    unfold form
    linarith
  have hm : 0*c+1*a ≤ 2^57 / b^3 := by
    simpa using (Nat.le_div_iff_mul_le (pow_pos hb 3)).mpr s.cap
  have ht := sound rs (by positivity) (by exact neg_neg_of_pos (by positivity))
    s.next.apos s.center.apos e hm (show verify _ (accept b) _ _ _ _ _ _ = true from h)
  simpa [accept, ← s.center.eq, Nat.mod_eq_zero_of_dvd s.four] using ht

end Erdos364.Cone
