import JSP300.SievePQA
import JSP300.Lucas
import Mathlib.Data.Nat.Sqrt

namespace Erdos364.Sieve.Square

def NoSquare : Prop := ∀ a : ℕ, ¬ Triple (a^2)

/-- Bound on a according to its divisibility by 4 and 3. -/
def cap (a : ℕ) : ℕ :=
  2^(56 - (if 4 ∣ a then 1 else 0) - (if 3 ∣ a then 5 else 0))

structure Case (a u v w z : ℕ) : Prop where
  triple : Triple (a^2)
  large : 1 < a
  even : 2 ∣ a
  small : a < cap a
  nine : 3 ∣ a ∨ a%9=1 ∨ a%9=8
  left : Rep (a-1) u v
  right : Rep (a+1) w z

def Head (T : ℕ) : Prop :=
  ∀ a u v w z, Case a u v w z → v ≤ T → z ≤ T → False

def Tail (T : ℕ) : Prop :=
  ∀ a u v w z, Case a u v w z → (T < v ∨ T < z) → False

variable {a u v w z : ℕ}

theorem Case.bigCap (h : Case a u v w z) : a < 2^56 := by
  exact h.small.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem Case.eq (h : Case a u v w z) : w^2*z^3 = u^2*v^3+2 := by
  rw [← h.left.eq,← h.right.eq]
  have := h.large
  omega

private theorem odd_of_rep {a u v : ℕ} (h : Rep a u v) (ho : ¬2 ∣ a) :
    u%2=1 ∧ v%2=1 := by
  have hu : ¬2 ∣ u := fun e => ho (h.eq.symm ▸
    dvd_mul_of_dvd_left (dvd_trans e (dvd_pow_self _ (by decide : 2≠0))) _)
  have hv : ¬2 ∣ v := fun e => ho (h.eq.symm ▸
    dvd_mul_of_dvd_right (dvd_trans e (dvd_pow_self _ (by decide : 3≠0))) _)
  omega

theorem Case.odd (h : Case a u v w z) : (u%2=1 ∧ v%2=1) ∧ (w%2=1 ∧ z%2=1) := by
  have := h.even
  have := h.large
  exact ⟨odd_of_rep h.left (by omega),odd_of_rep h.right (by omega)⟩

private lemma mod_eight {u v : ℕ} (hu : u%2=1) (hv : v%2=1) :
    (u^2*v^3)%8=v%8 := by
  have aux : ∀ i j : Fin 8, i.val%2=1 → j.val%2=1 →
      (i.val^2*j.val^3)%8=j.val := by decide +kernel
  rw [Nat.mul_mod,Nat.pow_mod,Nat.pow_mod v,← Nat.mul_mod]
  exact aux ⟨u%8,by omega⟩ ⟨v%8,by omega⟩ (by dsimp; omega) (by dsimp; omega)

theorem Case.mod_eight (h : Case a u v w z) : z%8=(v+2)%8 := by
  obtain ⟨⟨hu,hv⟩,hw,hz⟩ := h.odd
  have hv' := Square.mod_eight hu hv
  have hz' := Square.mod_eight hw hz
  rw [h.eq] at hz'
  omega

set_option maxRecDepth 8192

private theorem large_prime : Nat.Prime 41387713 := by
  exact Lucas.certify 41387713 5 26 [2,2,2,2,2,2,3,157,1373]
    (by simp only [Lucas.Factors,Nat.prime_def_minFac]; decide +kernel) (by decide +kernel)

def witnesses : List ℕ := [5,13,17,29,677,11353,41387713]

private theorem primes : Lucas.Factors witnesses := by
  unfold witnesses
  simp only [Lucas.Factors]
  exact ⟨by decide,by decide,by decide,by decide,
    Nat.prime_def_minFac.mpr (by decide +kernel),Nat.prime_def_minFac.mpr (by decide +kernel),large_prime,trivial⟩

private theorem witness_prime {p : ℕ} {l : List ℕ} (hp : p ∈ l)
    (hl : Lucas.Factors l) : Nat.Prime p := by
  induction l with
  | nil => simp at hp
  | cons x xs ih =>
    rw [Lucas.Factors] at hl
    rcases List.mem_cons.mp hp with rfl|h
    · exact hl.1
    · exact ih h hl.2

def badRight (a : ℕ) : Bool :=
  witnesses.any fun p => (a^2+1)%p==0 && (a^2+1)%(p^2)!=0

theorem badRight_sound (h : badRight a = true) : ¬ Triple (a^2) := by
  obtain ⟨p,hp,h⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
  intro ht
  exact h.2 (Nat.mod_eq_zero_of_dvd (powerful_iff.mp ht.right p (witness_prime hp primes)
    (Nat.dvd_of_mod_eq_zero h.1)))

def accept (v u : ℕ) : Bool := u%2 == 0 || badRight (u^2*v^3+1)

def check (v z : ℕ) : Bool :=
  let R := (v^3*z^3).sqrt
  let M := ((2^56-2)/v^3).sqrt
  if v < z then PQA.run R M (accept v) 48 true (z^3) 0 (v^3) 0 1
  else PQA.run R M (accept v) 48 false (v^3) 0 (z^3) 1 0

theorem check_sound (h : Case a u v w z) (ok : check v z = true) : False := by
  have hu := h.left.apos
  have hv := h.left.bpos
  have hw := h.right.apos
  have hz := h.right.bpos
  have hm : u ≤ ((2^56-2)/v^3).sqrt := by
    rw [Nat.le_sqrt',Nat.le_div_iff_mul_le (by positivity),← h.left.eq]
    have := h.bigCap
    omega
  have he : (w:ℤ)^2*z^3 = (u:ℤ)^2*v^3+2 := by exact_mod_cast h.eq
  have hh : accept v u = true := by
    unfold check at ok
    dsimp only at ok
    split at ok
    · have hs := PQA.sound (j:=w) (k:=u) 48 (by positivity) (by positivity) hw hu
        (by simp only [PQA.form]; push_cast; norm_num; linarith only [he])
        (by simpa using hm) ok
      simpa using hs
    · have hs := PQA.sound (j:=u) (k:=w) 48 (by positivity) (by positivity) hu hw
        (by simp only [PQA.form]; push_cast; norm_num; linarith only [he])
        (by simpa using hm) ok
      simpa using hs
  have hl : u^2*v^3+1 = a := by rw [← h.left.eq]; have := h.large; omega
  simp only [accept,h.odd.1.1,hl] at hh
  exact badRight_sound (by simpa using hh) h.triple

end Erdos364.Sieve.Square
