import JSP300.Sieve14Input
import JSP300.Sieve14Base
import JSP300.SieveTight

namespace Erdos364.Sieve.Mid
open Low (Slice)
open Real Score
noncomputable section
set_option maxHeartbeats 2400000

theorem slices_cover {b : ℕ} (hl : 16384 ≤ b) (hu : b < 32768) :
    ∃ w ∈ slices, w.lo ≤ b ∧ b < w.hi := by
  simp [slices]
  omega

private lemma logcut {x m i j : ℕ} (h : m ≤ x) (he : m=2^i*3^j) :
    (i:ℝ)*log 2 + (j:ℝ)*log 3 ≤ log x := by
  rw [he] at h
  have h1 := log_le_log (by positivity : (0:ℝ)<2^i*3^j) (by exact_mod_cast h : (2:ℝ)^i*3^j ≤ x)
  rwa [log_mul (by positivity) (by positivity),log_pow,log_pow] at h1

private def Pass (w : Slice) : Prop :=
  ∀ a b : ℕ, w.lo ≤ b → ∀ r s : ℝ,
    0.34258*log a + 1.04577*log b ≤ 10.12 + r*log 2 + s*log 3 →
    ((s = 2.021 → (r = 0.54 → a < w.two) ∧ (r = 0.76 → a < w.odd) ∧
      (r = 0.16 → a < w.rest)) ∧ (s = 0.91 → r ≤ 0.76 → a < w.active))

private theorem pass_all {w : Slice} (hw : w ∈ slices) : Pass w := by
  have l2 := log_two_gt_d9
  have u2 := log_two_lt_d9
  have l3 := log_three_gt_d9
  have u3 := log_three_lt_d9
  simp only [slices,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · intro a b hb r s h
    have hlog := logcut hb (i:=14) (j:=0) (by decide)
    constructor
    · intro hs; subst s
      refine ⟨?_,?_,?_⟩ <;> intro he <;> subst r <;> by_contra! ha
      · have := logcut ha (i:=3) (j:=5) (by decide)
        norm_num at this hlog
        linarith
      · have := logcut ha (i:=2) (j:=6) (by decide)
        norm_num at this hlog
        linarith
      · have := logcut ha (i:=5) (j:=3) (by decide)
        norm_num at this hlog
        linarith
    · intro hs hr; subst s
      by_contra! ha
      have := logcut ha (i:=0) (j:=4) (by decide)
      norm_num at this hlog
      linarith [mul_le_mul_of_nonneg_right hr (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
  · intro a b hb r s h
    have hlog := logcut hb (i:=3) (j:=7) (by decide)
    constructor
    · intro hs; subst s
      refine ⟨?_,?_,?_⟩ <;> intro he <;> subst r <;> by_contra! ha
      · have := logcut ha (i:=9) (j:=1) (by decide)
        norm_num at this hlog
        linarith
      · have := logcut ha (i:=8) (j:=2) (by decide)
        norm_num at this hlog
        linarith
      · have := logcut ha (i:=0) (j:=6) (by decide)
        norm_num at this hlog
        linarith
    · intro hs hr; subst s
      by_contra! ha
      have := logcut ha (i:=3) (j:=2) (by decide)
      norm_num at this hlog
      linarith [mul_le_mul_of_nonneg_right hr (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
  · intro a b hb r s h
    have hlog := logcut hb (i:=11) (j:=2) (by decide)
    constructor
    · intro hs; subst s
      refine ⟨?_,?_,?_⟩ <;> intro he <;> subst r <;> by_contra! ha
      · have := logcut ha (i:=4) (j:=4) (by decide)
        norm_num at this hlog
        linarith
      · have := logcut ha (i:=11) (j:=0) (by decide)
        norm_num at this hlog
        linarith
      · have := logcut ha (i:=3) (j:=4) (by decide)
        norm_num at this hlog
        linarith
    · intro hs hr; subst s
      by_contra! ha
      have := logcut ha (i:=6) (j:=0) (by decide)
      norm_num at this hlog
      linarith [mul_le_mul_of_nonneg_right hr (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
  · intro a b hb r s h
    have hlog := logcut hb (i:=0) (j:=9) (by decide)
    constructor
    · intro hs; subst s
      refine ⟨?_,?_,?_⟩ <;> intro he <;> subst r <;> by_contra! ha
      · have := logcut ha (i:=10) (j:=0) (by decide)
        norm_num at this hlog
        linarith
      · have := logcut ha (i:=6) (j:=3) (by decide)
        norm_num at this hlog
        linarith
      · have := logcut ha (i:=1) (j:=5) (by decide)
        norm_num at this hlog
        linarith
    · intro hs hr; subst s
      by_contra! ha
      have := logcut ha (i:=4) (j:=1) (by decide)
      norm_num at this hlog
      linarith [mul_le_mul_of_nonneg_right hr (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
  · intro a b hb r s h
    have hlog := logcut hb (i:=8) (j:=4) (by decide)
    constructor
    · intro hs; subst s
      refine ⟨?_,?_,?_⟩ <;> intro he <;> subst r <;> by_contra! ha
      · have := logcut ha (i:=2) (j:=5) (by decide)
        norm_num at this hlog
        linarith
      · have := logcut ha (i:=1) (j:=6) (by decide)
        norm_num at this hlog
        linarith
      · have := logcut ha (i:=4) (j:=3) (by decide)
        norm_num at this hlog
        linarith
    · intro hs hr; subst s
      by_contra! ha
      have := logcut ha (i:=4) (j:=1) (by decide)
      norm_num at this hlog
      linarith [mul_le_mul_of_nonneg_right hr (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
  · intro a b hb r s h
    have hlog := logcut hb (i:=5) (j:=6) (by decide)
    constructor
    · intro hs; subst s
      refine ⟨?_,?_,?_⟩ <;> intro he <;> subst r <;> by_contra! ha
      · have := logcut ha (i:=3) (j:=4) (by decide)
        norm_num at this hlog
        linarith
      · have := logcut ha (i:=2) (j:=5) (by decide)
        norm_num at this hlog
        linarith
      · have := logcut ha (i:=5) (j:=2) (by decide)
        norm_num at this hlog
        linarith
    · intro hs hr; subst s
      by_contra! ha
      have := logcut ha (i:=0) (j:=3) (by decide)
      norm_num at this hlog
      linarith [mul_le_mul_of_nonneg_right hr (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
  · intro a b hb r s h
    have hlog := logcut hb (i:=13) (j:=1) (by decide)
    constructor
    · intro hs; subst s
      refine ⟨?_,?_,?_⟩ <;> intro he <;> subst r <;> by_contra! ha
      · have := logcut ha (i:=6) (j:=2) (by decide)
        norm_num at this hlog
        linarith
      · have := logcut ha (i:=5) (j:=3) (by decide)
        norm_num at this hlog
        linarith
      · have := logcut ha (i:=0) (j:=5) (by decide)
        norm_num at this hlog
        linarith
    · intro hs hr; subst s
      by_contra! ha
      have := logcut ha (i:=3) (j:=1) (by decide)
      norm_num at this hlog
      linarith [mul_le_mul_of_nonneg_right hr (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
  · intro a b hb r s h
    have hlog := logcut hb (i:=2) (j:=8) (by decide)
    constructor
    · intro hs; subst s
      refine ⟨?_,?_,?_⟩ <;> intro he <;> subst r <;> by_contra! ha
      · have := logcut ha (i:=4) (j:=3) (by decide)
        norm_num at this hlog
        linarith
      · have := logcut ha (i:=0) (j:=6) (by decide)
        norm_num at this hlog
        linarith
      · have := logcut ha (i:=3) (j:=3) (by decide)
        norm_num at this hlog
        linarith
    · intro hs hr; subst s
      by_contra! ha
      have := logcut ha (i:=3) (j:=1) (by decide)
      norm_num at this hlog
      linarith [mul_le_mul_of_nonneg_right hr (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
  · intro a b hb r s h
    have hlog := logcut hb (i:=10) (j:=3) (by decide)
    constructor
    · intro hs; subst s
      refine ⟨?_,?_,?_⟩ <;> intro he <;> subst r <;> by_contra! ha
      · have := logcut ha (i:=7) (j:=1) (by decide)
        norm_num at this hlog
        linarith
      · have := logcut ha (i:=6) (j:=2) (by decide)
        norm_num at this hlog
        linarith
      · have := logcut ha (i:=6) (j:=1) (by decide)
        norm_num at this hlog
        linarith
    · intro hs hr; subst s
      by_contra! ha
      have := logcut ha (i:=1) (j:=2) (by decide)
      norm_num at this hlog
      linarith [mul_le_mul_of_nonneg_right hr (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
  · intro a b hb r s h
    have hlog := logcut hb (i:=7) (j:=5) (by decide)
    constructor
    · intro hs; subst s
      refine ⟨?_,?_,?_⟩ <;> intro he <;> subst r <;> by_contra! ha
      · have := logcut ha (i:=8) (j:=0) (by decide)
        norm_num at this hlog
        linarith
      · have := logcut ha (i:=4) (j:=3) (by decide)
        norm_num at this hlog
        linarith
      · have := logcut ha (i:=7) (j:=0) (by decide)
        norm_num at this hlog
        linarith
    · intro hs hr; subst s
      by_contra! ha
      have := logcut ha (i:=2) (j:=1) (by decide)
      norm_num at this hlog
      linarith [mul_le_mul_of_nonneg_right hr (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

theorem band_valid {n a b : ℕ} (budget14 : Budget14) (h : Triple n) (f : Rep n a b)
    (hb : 16384 ≤ b) {w : Slice} (hw : w ∈ slices) (hl : w.lo ≤ b) : w.valid a b := by
  have hbl := logcut hb (i:=14) (j:=0) (by decide)
  norm_num at hbl
  have hL : 27.4 ≤ log n := by
    have hn : b^3 ≤ n := by
      rw [f.eq]
      exact Nat.le_mul_of_pos_left _ (pow_pos f.apos _)
    have hpb := f.bpos
    have hs := log_le_log (by positivity : (0:ℝ)<(b:ℝ)^3)
      (by exact_mod_cast hn : (b:ℝ)^3 ≤ n)
    rw [log_pow] at hs
    norm_num at hs
    linarith [Real.log_two_gt_d9]
  have H := budget14 h f hL
  have hd : 3 ∣ n ↔ 3 ∣ a*b := by
    rw [f.eq,Nat.prime_three.dvd_mul,Nat.prime_three.dvd_mul]
    constructor
    · exact Or.imp Nat.prime_three.dvd_of_dvd_pow Nat.prime_three.dvd_of_dvd_pow
    · exact Or.imp (fun e => dvd_pow e (by decide)) (fun e => dvd_pow e (by decide))

  obtain ⟨hin,hact⟩ := pass_all hw a b hl _ _ H
  by_cases h3 : 3 ∣ n
  · left
    have h3p := Nat.prime_three.factorization_pos_of_dvd
      (Nat.zero_lt_one.trans h.big).ne' h3
    refine ⟨Nat.mod_eq_zero_of_dvd (hd.mp h3),hact (by simp [fee3,h3p.ne']) ?_⟩
    unfold fee2; split_ifs <;> norm_num
  right
  refine ⟨fun he => h3 (hd.mpr (Nat.dvd_of_mod_eq_zero he)),mod_nine h f h3,?_⟩
  have h3f : fee3 (n.factorization 3) = 2.021 :=
    by simp [fee3,Nat.factorization_eq_zero_of_not_dvd h3]
  obtain ⟨h2,ho,hr⟩ := hin h3f
  have h23 : n.factorization 2=2 → a%4=2 ∧ b%2=1 := by
    intro he
    refine ⟨two_in_a f he,?_⟩
    by_contra! hn
    have hpos := Nat.prime_two.factorization_pos_of_dvd f.bpos.ne' (show 2 ∣ b by omega)
    rw [f.val] at he
    omega
  have hor : n.factorization 2=3 → a%2=1 := three_in_two f
  have hrle : w.rest ≤ w.two ∧ w.rest ≤ w.odd := by
    simp only [slices,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  unfold fee2 at h2 ho hr
  by_cases e2 : n.factorization 2 = 2
  · have hi := h2 (by simp [e2])
    have := h23 e2
    split_ifs <;> omega
  by_cases e3 : n.factorization 2 = 3
  · have hi := ho (by simp [e3])
    simp only [hor e3,ite_true]
    exact hi
  have hi := hr (by simp [e2,e3])
  split_ifs <;> omega

end
end Erdos364.Sieve.Mid
