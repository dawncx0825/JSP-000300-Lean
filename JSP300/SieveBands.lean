import JSP300.SieveEdge

namespace Erdos364.Sieve
open Real Score

structure Band where
  lo : ℕ
  hi : ℕ
  two : ℕ
  odd : ℕ
  rest : ℕ

def bands : List Band := [
  ⟨65536,73728,108,192,54⟩, ⟨73728,82944,81,128,36⟩,
  ⟨82944,98304,54,96,27⟩, ⟨98304,110592,32,54,16⟩,
  ⟨110592,124416,24,36,12⟩, ⟨124416,131072,16,24,8⟩]

def Band.valid (w : Band) (a b : ℕ) : Prop :=
  ((a*b)%3=0 ∧ a < 6 ∧ b < 82944) ∨
  ((a*b)%3 ≠ 0 ∧ (a%9=1 ∨ a%9=8) ∧
    (if a%2=1 then a < w.odd else if a%4=2 ∧ b%2=1 then a < w.two else a < w.rest))

theorem bands_cover {b : ℕ} (hl : 65536 ≤ b) (hu : b < 2^17) :
    ∃ w ∈ bands, w.lo ≤ b ∧ b < w.hi := by
  simp [bands]
  omega

private lemma logcut {x m i j : ℕ} (h : m ≤ x) (he : m=2^i*3^j) :
    (i:ℝ)*log 2 + (j:ℝ)*log 3 ≤ log x := by
  rw [he] at h
  have h1 := log_le_log (by positivity : (0:ℝ)<2^i*3^j) (by exact_mod_cast h : (2:ℝ)^i*3^j ≤ x)
  rwa [log_mul (by positivity) (by positivity),log_pow,log_pow] at h1

private def Pass (w : Band) : Prop :=
  ∀ a b : ℕ, w.lo ≤ b → ∀ r : ℝ,
    0.34258*log a + 1.04577*log b ≤ 10.607 + r*log 2 + 2.021*log 3 →
    (r = 0.54 → a < w.two) ∧ (r = 0.76 → a < w.odd) ∧ (r = 0.16 → a < w.rest)

private theorem pass_all {w : Band} (hw : w ∈ bands) : Pass w := by
  have l2 := log_two_gt_d9
  have u2 := log_two_lt_d9
  have l3 := log_three_gt_d9
  have u3 := log_three_lt_d9
  simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl
  · intro a b hb r h
    have hlog := logcut hb (i:=16) (j:=0) (by decide)
    refine ⟨?_,?_,?_⟩ <;> intro he <;> subst r <;> by_contra! ha
    · have := logcut ha (i:=2) (j:=3) (by decide)
      norm_num at this hlog
      linarith
    · have := logcut ha (i:=6) (j:=1) (by decide)
      norm_num at this hlog
      linarith
    · have := logcut ha (i:=1) (j:=3) (by decide)
      norm_num at this hlog
      linarith
  · intro a b hb r h
    have hlog := logcut hb (i:=13) (j:=2) (by decide)
    refine ⟨?_,?_,?_⟩ <;> intro he <;> subst r <;> by_contra! ha
    · have := logcut ha (i:=0) (j:=4) (by decide)
      norm_num at this hlog
      linarith
    · have := logcut ha (i:=7) (j:=0) (by decide)
      norm_num at this hlog
      linarith
    · have := logcut ha (i:=2) (j:=2) (by decide)
      norm_num at this hlog
      linarith
  · intro a b hb r h
    have hlog := logcut hb (i:=10) (j:=4) (by decide)
    refine ⟨?_,?_,?_⟩ <;> intro he <;> subst r <;> by_contra! ha
    · have := logcut ha (i:=1) (j:=3) (by decide)
      norm_num at this hlog
      linarith
    · have := logcut ha (i:=5) (j:=1) (by decide)
      norm_num at this hlog
      linarith
    · have := logcut ha (i:=0) (j:=3) (by decide)
      norm_num at this hlog
      linarith
  · intro a b hb r h
    have hlog := logcut hb (i:=15) (j:=1) (by decide)
    refine ⟨?_,?_,?_⟩ <;> intro he <;> subst r <;> by_contra! ha
    · have := logcut ha (i:=5) (j:=0) (by decide)
      norm_num at this hlog
      linarith
    · have := logcut ha (i:=1) (j:=3) (by decide)
      norm_num at this hlog
      linarith
    · have := logcut ha (i:=4) (j:=0) (by decide)
      norm_num at this hlog
      linarith
  · intro a b hb r h
    have hlog := logcut hb (i:=12) (j:=3) (by decide)
    refine ⟨?_,?_,?_⟩ <;> intro he <;> subst r <;> by_contra! ha
    · have := logcut ha (i:=3) (j:=1) (by decide)
      norm_num at this hlog
      linarith
    · have := logcut ha (i:=2) (j:=2) (by decide)
      norm_num at this hlog
      linarith
    · have := logcut ha (i:=2) (j:=1) (by decide)
      norm_num at this hlog
      linarith
  · intro a b hb r h
    have hlog := logcut hb (i:=9) (j:=5) (by decide)
    refine ⟨?_,?_,?_⟩ <;> intro he <;> subst r <;> by_contra! ha
    · have := logcut ha (i:=4) (j:=0) (by decide)
      norm_num at this hlog
      linarith
    · have := logcut ha (i:=3) (j:=1) (by decide)
      norm_num at this hlog
      linarith
    · have := logcut ha (i:=3) (j:=0) (by decide)
      norm_num at this hlog
      linarith

theorem band_valid {n a b : ℕ} (frame : FrameEstimate) (h : Triple n) (f : Rep n a b)
    (hb : 65536 ≤ b) {w : Band} (hw : w ∈ bands) (hl : w.lo ≤ b) : w.valid a b := by
  have hbl := logcut hb (i:=16) (j:=0) (by decide)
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
  have H := budget frame h f hL
  have hd : 3 ∣ n ↔ 3 ∣ a*b := by
    rw [f.eq,Nat.prime_three.dvd_mul,Nat.prime_three.dvd_mul]
    constructor
    · exact Or.imp Nat.prime_three.dvd_of_dvd_pow Nat.prime_three.dvd_of_dvd_pow
    · exact Or.imp (fun e => dvd_pow e (by decide)) (fun e => dvd_pow e (by decide))
  by_cases h3 : 3 ∣ n
  · left
    have hhi : b < 82944 := by
      by_contra! hbad
      exact (window frame h f).2.1 hbad h3
    refine ⟨Nat.mod_eq_zero_of_dvd (hd.mp h3),?_,hhi⟩
    have h3p := Nat.prime_three.factorization_pos_of_dvd
      (Nat.zero_lt_one.trans h.big).ne' h3
    have h3f : fee3 (n.factorization 3) = 0.91 := by simp [fee3,h3p.ne']
    rw [h3f] at H
    by_contra! ha
    have hh := logcut ha (i:=1) (j:=1) (by decide)
    norm_num at hh
    unfold fee2 at H
    split_ifs at H <;> linarith [log_two_gt_d9,log_three_gt_d9,log_two_lt_d9,log_three_lt_d9]
  right
  refine ⟨fun he => h3 (hd.mpr (Nat.dvd_of_mod_eq_zero he)),mod_nine h f h3,?_⟩
  have h3f : fee3 (n.factorization 3) = 2.021 :=
    by simp [fee3,Nat.factorization_eq_zero_of_not_dvd h3]
  rw [h3f] at H
  obtain ⟨h2,ho,hr⟩ := pass_all hw a b hl _ H
  have h23 : n.factorization 2=2 → a%4=2 ∧ b%2=1 := by
    intro he
    refine ⟨two_in_a f he,?_⟩
    by_contra! hn
    have hpos := Nat.prime_two.factorization_pos_of_dvd f.bpos.ne' (show 2 ∣ b by omega)
    rw [f.val] at he
    omega
  have hor : n.factorization 2=3 → a%2=1 := three_in_two f
  have hrle : w.rest ≤ w.two ∧ w.rest ≤ w.odd := by
    simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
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

end Erdos364.Sieve
