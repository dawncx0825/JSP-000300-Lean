import JSP300.SieveSquareBridge
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

namespace Erdos364.Sieve.Square

/-- If left is true the known powerful number is a−1. Otherwise it is a+1. -/
def root (left : Bool) (m : ℕ) := if left then m+1 else m-1

def alt (left : Bool) (a : ℕ) := if left then a+1 else a-1

def select (v a : ℕ) : Prop :=
  v%2=1 ∧ v%9≠0 ∧ (3 ∣ a ∨ a%9=1 ∨ a%9=8)

instance select_dec (v a : ℕ) : Decidable (select v a) := by
  unfold select
  infer_instance

def side (reject : ℕ → Bool) (T : ℕ) (left : Bool) (u : ℕ) : Bool :=
  (List.range 36).all fun i =>
    let x := T+1+i
    let a := root left (u^2*x^3)
    if select x a then
      let L := cap a - (if left then 2 else 0)
      let V := Nat.nthRoot 3 (L/u^2)
      (List.range ((V+36-x)/36)).all fun j =>
        let q := root left (u^2*(x+36*j)^3)
        reject (alt left q) || badRight q
    else true

def upper (T : ℕ) := (2^56/(T+1)^3).sqrt

def both (reject : ℕ → Bool) (T i : ℕ) : Bool :=
  side reject T true (2*i+1) && side reject T false (2*i+1)

private theorem congr_root (left : Bool) {u x j : ℕ} (hu : 0 < u) (hx : 0 < x) :
    root left (u^2*(x+36*j)^3)%36 = root left (u^2*x^3)%36 := by
  have h : (x+36*j)%36=x%36 := by omega
  have he : (u^2*(x+36*j)^3)%36 = (u^2*x^3)%36 := by
    rw [Nat.mul_mod,Nat.mul_mod (u^2) (x^3),Nat.pow_mod (x+36*j),Nat.pow_mod x,h]
  have : 0 < u^2*(x+36*j)^3 := by positivity
  have : 0 < u^2*x^3 := by positivity
  unfold root
  split <;> omega

theorem side_sound {reject : ℕ → Bool} (safe : ∀ m, reject m = true → ¬ Nat.Powerful m)
    {T a u v : ℕ} {left : Bool} (ha : a < cap a) (hn : 3 ∣ a ∨ a%9=1 ∨ a%9=8)
    (hu : 0 < u) (hv : T < v) (hs : Squarefree v) (ho : v%2=1)
    (he : root left (u^2*v^3)=a) (hp : Nat.Powerful (alt left a)) (ht : Triple (a^2))
    (ok : side reject T left u = true) : False := by
  let i := (v-(T+1))%36
  let j := (v-(T+1))/36
  let x := T+1+i
  have hi : i < 36 := by unfold i; omega
  have hx : 0 < x := by unfold x; omega
  have hvx : x+36*j=v := by unfold x i j; omega
  let a0 := root left (u^2*x^3)
  have h0 : a%36=a0%36 := by
    have hh := congr_root (j:=j) left hu hx
    rw [hvx,he] at hh
    exact hh
  have h9 : v%9≠0 := by
    intro h
    exact Nat.prime_three.not_isUnit (hs 3 (Nat.dvd_of_mod_eq_zero h))
  have hg : select x a0 := by unfold select; omega
  have hcap : cap a0=cap a := by
    unfold cap
    split_ifs <;> first | rfl | omega
  let L := cap a0 - (if left then 2 else 0)
  let V := Nat.nthRoot 3 (L/u^2)
  have hV : v ≤ V := by
    rw [show V=Nat.nthRoot 3 (L/u^2) by rfl,Nat.le_nthRoot_iff (by decide),
      Nat.le_div_iff_mul_le (by positivity),Nat.mul_comm]
    unfold L
    rw [hcap]
    unfold root at he
    split_ifs at he ⊢ <;> omega
  have hj : j < (V+36-x)/36 := by omega
  have hh := List.all_eq_true.mp ok i (List.mem_range.mpr hi)
  change (if select x a0 then
      (List.range ((V+36-x)/36)).all fun j =>
        let q := root left (u^2*(x+36*j)^3)
        reject (alt left q) || badRight q
    else true) = true at hh
  rw [ite_eq_left hg] at hh
  have hr := List.all_eq_true.mp hh j (List.mem_range.mpr hj)
  simp only [hvx,he,Bool.or_eq_true] at hr
  exact hr.elim (fun h => safe _ h hp) (fun h => badRight_sound h ht)

private theorem coeff_bound {a u v T : ℕ} (ha : a ≤ 2^56) (hr : Rep a u v)
    (hv : T < v) : u ≤ upper T := by
  rw [upper,Nat.le_sqrt',Nat.le_div_iff_mul_le (by positivity)]
  rw [hr.eq] at ha
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hv _)).trans ha

theorem tail_of_both {reject : ℕ → Bool} (safe : ∀ m, reject m = true → ¬ Nat.Powerful m)
    {T : ℕ} (ok : ∀ i, i < (upper T + 1)/2 → both reject T i=true) : Tail T := by
  intro a u v w z h hbig
  obtain ⟨⟨hu,hv⟩,hw,hz⟩ := h.odd
  have ha := h.bigCap
  have hb := h.large
  rcases hbig with hbig|hbig
  · have hc := coeff_bound (by omega) h.left hbig
    have h1 := ok (u/2) (by omega)
    rw [both,Bool.and_eq_true,show 2*(u/2)+1=u by omega] at h1
    apply side_sound safe h.small h.nine h.left.apos hbig h.left.sf hv _ _ h.triple h1.1
    · simp only [root,ite_true,← h.left.eq]; omega
    · exact (neighbor h.triple).2.2.2
  · have hc := coeff_bound (by omega) h.right hbig
    have h1 := ok (w/2) (by omega)
    rw [both,Bool.and_eq_true,show 2*(w/2)+1=w by omega] at h1
    apply side_sound safe h.small h.nine h.right.apos hbig h.right.sf hz _ _ h.triple h1.2
    · simp [root,← h.right.eq]
    · exact (neighbor h.triple).2.2.1

end Erdos364.Sieve.Square
