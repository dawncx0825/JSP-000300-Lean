import JSP300.Cover
import Mathlib.Data.Int.ModEq

/-! In each short-vector cone we discard residue classes modulo 9 and 7
where the normalized binary cubic cannot represent 1. Both coordinate
changes are performed on integral forms, including at primes dividing
the leading coefficient of the reduced form. -/
namespace Erdos364.Three.Mask
open Long Zsqrtd Erdos364.Lattice

variable {D a C : ℤ} {g u v x y s : Zsqrtd D} {w j k m : ℕ}

def bit (m w j k : ℕ) : Bool := (w >>> (j*m+k)) % 2 == 1

def accept (w j k : ℕ) : Bool :=
  w == 0 || (bit 9 w (j%9) (k%9) && bit 7 (w >>> 81) (j%7) (k%7))

def avoids (m : ℕ) (f : Form) : Bool :=
  (List.range m).all fun r => (List.range m).all fun l =>
    (f.eval r l) % (m:ℤ) != 1

def check (m : ℕ) (a : ℤ) (u v x y : Zsqrtd D) (w : ℕ) : Bool :=
  (List.range m).all fun j => (List.range m).all fun k =>
    bit m w j k || avoids m (cubeForm a (lin x y j k) u v)

def valid (a : ℤ) (u v x y : Zsqrtd D) (w : ℕ) : Bool :=
  w == 0 || (check 9 a u v x y w && check 7 a u v x y (w >>> 81))

private lemma eval_mod {i j r l : ℤ} (f : Form)
    (hi : i ≡ r [ZMOD (m:ℤ)]) (hj : j ≡ l [ZMOD (m:ℤ)]) :
    f.eval i j ≡ f.eval r l [ZMOD (m:ℤ)] := by
  cases f with
  | quad a b c =>
    exact (((hi.pow 2).mul_left a).add ((hi.mul_left (2*b)).mul hj)).add
      ((hj.pow 2).mul_left c)
  | cube a b c d =>
    exact ((((hi.pow 3).mul_left a).add
      (((hi.pow 2).mul_left (3*b)).mul hj)).add
      ((hi.mul_left (3*c)).mul (hj.pow 2))).add ((hj.pow 3).mul_left d)

private lemma reduced (i : ℤ) (hm : 1 < m) :
    ∃ r : ℕ, r < m ∧ i ≡ (r:ℤ) [ZMOD (m:ℤ)] := by
  have hpos : (0:ℤ) < m := by omega
  have h := Int.emod_nonneg i hpos.ne'
  have h' := Int.emod_lt_of_pos i hpos
  refine ⟨(i%(m:ℤ)).toNat,by omega,?_⟩
  show i%(m:ℤ) = ((i%(m:ℤ)).toNat:ℤ)%(m:ℤ)
  rw [Int.toNat_of_nonneg h,Int.emod_emod]

private lemma nat_mod (j m : ℕ) : (j:ℤ) ≡ ((j%m:ℕ):ℤ) [ZMOD (m:ℤ)] := by
  show (j:ℤ)%(m:ℤ) = ((j%m:ℕ):ℤ)%(m:ℤ)
  rw [Int.natCast_mod,Int.emod_emod]

private lemma hit {f : Form} {i j : ℤ} (hm : 1 < m)
    (he : f.eval i j ≡ 1 [ZMOD (m:ℤ)]) (h : avoids m f = true) : False := by
  obtain ⟨r,hr,hi⟩ := reduced i hm
  obtain ⟨l,hl,hj⟩ := reduced j hm
  have ht := List.all_eq_true.mp (List.all_eq_true.mp h r (List.mem_range.mpr hr))
    l (List.mem_range.mpr hl)
  have hh : f.eval r l % (m:ℤ) = 1%(m:ℤ) := (eval_mod f hi hj).symm.trans he
  rw [Int.emod_eq_of_lt (by decide : (0:ℤ) ≤ 1) (by omega : (1:ℤ)<m)] at hh
  exact (bne_iff_ne.mp ht) hh

private lemma bit_sound (hm : 1 < m) (ha : 0 < a) (hn : g.norm = a*C)
    (hb : IsBasis a (star g) 2 u v)
    (hx : x ∈ (J a g)^3) (hy : y ∈ (J a g)^3)
    (hs : s ∈ (J a (star g))^2)
    (hr : ((lin x y (j:ℤ) (k:ℤ))^2*s^3).re = a^6)
    (hok : check m a u v x y w = true) :
    bit m w (j%m) (k%m) = true := by
  have hm' : 0 < m := by omega
  have hh := List.all_eq_true.mp
    (List.all_eq_true.mp hok (j%m) (List.mem_range.mpr (Nat.mod_lt j hm')))
    (k%m) (List.mem_range.mpr (Nat.mod_lt k hm'))
  simp only [Bool.or_eq_true] at hh
  rcases hh with hh|hh
  · exact hh
  exfalso
  let r := ((j%m:ℕ):ℤ)
  let l := ((k%m:ℕ):ℤ)
  let t := lin x y r l
  have ht : t ∈ (J a g)^3 :=
    Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_left _ _ hy)
  obtain ⟨p,q,hpq⟩ := hb.span ha (show (star g).norm = a*C by rw [norm_conj,hn]) hs
  change s = lin u v p q at hpq
  have h1 : (quadForm a s x y).eval j k = 1 := by
    apply mul_left_cancel₀ (pow_ne_zero 6 ha.ne')
    rw [← quadratic_form ha hn hx hy hs,mul_one,hr]
  have h2 : (cubeForm a t u v).eval p q = (quadForm a s x y).eval r l := by
    apply mul_left_cancel₀ (pow_ne_zero 6 ha.ne')
    rw [← cubic_form ha hn ht hb.left hb.right,← quadratic_form ha hn hx hy hs,← hpq]
  apply hit (f:=cubeForm a t u v) (i:=p) (j:=q) hm _ hh
  rw [h2,← h1]
  exact (eval_mod _ (nat_mod j m) (nat_mod k m)).symm

theorem sound (ha : 0 < a) (hn : g.norm = a*C) (hb : IsBasis a (star g) 2 u v)
    (hx : x ∈ (J a g)^3) (hy : y ∈ (J a g)^3)
    (hs : s ∈ (J a (star g))^2)
    (hr : ((lin x y (j:ℤ) (k:ℤ))^2*s^3).re = a^6)
    (hok : valid a u v x y w = true) : accept w j k = true := by
  simp only [valid,Bool.or_eq_true,Bool.and_eq_true] at hok
  simp only [accept,Bool.or_eq_true,Bool.and_eq_true]
  rcases hok with h|⟨h9,h7⟩
  · exact .inl h
  exact .inr ⟨bit_sound (by decide) ha hn hb hx hy hs hr h9,
    bit_sound (by decide) ha hn hb hx hy hs hr h7⟩

end Erdos364.Three.Mask
#print axioms Erdos364.Three.Mask.sound
