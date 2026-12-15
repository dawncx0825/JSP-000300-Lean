import JSP300.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

namespace Erdos364.Sieve

/-- A cover guarantees that every integer d between 2 and k shares a
factor with P. There is no assumption on P's other prime factors. -/
def cover (P k : ℕ) : Bool :=
  (List.range (k+1)).all fun d => decide (d≤1 ∨ 1<d.gcd P)

lemma cover_sound {P k d : ℕ} (h : cover P k = true) (hd : d.Coprime P)
    (hn : 1 < d) : k < d := by
  by_contra! hh
  have he : d ≤ 1 ∨ 1 < d.gcd P :=
    of_decide_eq_true (List.all_eq_true.mp h d (List.mem_range.mpr (Nat.lt_succ_of_le hh)))
  rw [hd.gcd_eq_one] at he
  omega

private lemma strip_aux {r g : ℕ} (h : Nat.Powerful (r*g)) (hc : r.Coprime g) :
    Nat.Powerful r := by
  apply powerful_iff.mpr
  intro p hp hd
  exact ((hc.of_dvd_left hd).pow_left 2).dvd_of_dvd_mul_right
    (powerful_iff.mp h p hp (dvd_mul_of_dvd_left hd _))

/-- A powerful integer of size at most k^5 with no small prime divisor
is either a square or a cube. -/
theorem rough_powers {P k r : ℕ} (coverP : cover P k = true)
    (hp : Nat.Powerful r) (hc : r.Coprime P) (hr : 0 < r) (hl : r ≤ k^5) :
    (∃ c, c^2=r) ∨ (∃ d, d^3=r) := by
  obtain ⟨c,d,f⟩ := decompose hr hp
  by_cases he : c=1
  · exact Or.inr ⟨d,by simp [f.eq,he]⟩
  by_cases hd : d=1
  · exact Or.inl ⟨c,by simp [f.eq,hd]⟩
  have hcd : c ∣ r := by rw [f.eq]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _
  have hdd : d ∣ r := by rw [f.eq]; exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 3 ≠ 0)) _
  have hkc := cover_sound coverP (hc.of_dvd_left hcd) (by have := f.apos; omega)
  have hkd := cover_sound coverP (hc.of_dvd_left hdd) (by have := f.bpos; omega)
  have hh : (k+1)^5 ≤ r := by
    rw [show 5=2+3 by rfl,pow_add,f.eq]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hkc _) (Nat.pow_le_pow_left hkd _)
  have := (Nat.pow_le_pow_iff_left (by decide : 5≠0)).mp (hh.trans hl)
  omega

def mask (e q m : ℕ) : Bool :=
  (List.range q).all fun i => m.testBit ((i^e)%q)

private lemma mask_sound {e q m : ℕ} (hh : mask e q m = true) (hq : 0 < q)
    (x : ℕ) : m.testBit ((x^e)%q) = true := by
  have h := List.all_eq_true.mp hh (x%q) (List.mem_range.mpr (Nat.mod_lt _ hq))
  rwa [← Nat.pow_mod] at h

private def test2 (r : ℕ) : Bool :=
    (144680414395695635:ℕ).testBit (r%64) &&
    (23:ℕ).testBit (r%7) &&
    (5659:ℕ).testBit (r%13) &&
    (199411:ℕ).testBit (r%19) &&
    (303908791:ℕ).testBit (r%31) &&
    (96068509339:ℕ).testBit (r%37) &&
    (3678700564051:ℕ).testBit (r%43) &&
    Nat.nthRoot 2 r ^ 2 == r

private lemma test2_sound (x : ℕ) : test2 (x^2) = true := by
  simp only [test2, Bool.and_eq_true,Nat.nthRoot_pow (by decide : 2 ≠ 0),beq_iff_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,True.intro⟩
  all_goals exact mask_sound (by decide +kernel) (by decide) x

private def test3 (r : ℕ) : Bool :=
    (259:ℕ).testBit (r%9) &&
    (67:ℕ).testBit (r%7) &&
    (4387:ℕ).testBit (r%13) &&
    (268675:ℕ).testBit (r%19) &&
    (1753317655:ℕ).testBit (r%31) &&
    (71613566275:ℕ).testBit (r%37) &&
    (7185620863255:ℕ).testBit (r%43) &&
    Nat.nthRoot 3 r ^ 3 == r

private lemma test3_sound (x : ℕ) : test3 (x^3) = true := by
  simp only [test3, Bool.and_eq_true,Nat.nthRoot_pow (by decide : 3 ≠ 0),beq_iff_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,True.intro⟩
  all_goals exact mask_sound (by decide +kernel) (by decide) x

def roughReject (P k m : ℕ) : Bool :=
  let r := m / m.gcd (P^3)
  0 < r && r ≤ k^5 && r.gcd P == 1 && !(test2 r || test3 r)

theorem rough_sound {P k m : ℕ} (hh : cover P k = true)
    (h : roughReject P k m = true) : ¬ Nat.Powerful m := by
  intro hp
  let g := m.gcd (P^3)
  let r := m/g
  have hdiv : g ∣ m := Nat.gcd_dvd_left _ _
  have hcop : g ∣ P^3 := Nat.gcd_dvd_right _ _
  have he : r*g=m := Nat.div_mul_cancel hdiv
  simp only [roughReject,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  have hc : r.Coprime P := h.1.2
  have hpr := strip_aux (show Nat.Powerful (r*g) by rw [he]; exact hp)
    ((hc.pow_right 3).of_dvd_right hcop)
  have hn : (!(test2 r || test3 r)) = true := h.2
  rcases rough_powers hh hpr hc h.1.1.1 h.1.1.2 with ⟨x,hx⟩|⟨x,hx⟩
  · rw [←hx,test2_sound] at hn; contradiction
  · rw [←hx,test3_sound] at hn; simp at hn

end Erdos364.Sieve
