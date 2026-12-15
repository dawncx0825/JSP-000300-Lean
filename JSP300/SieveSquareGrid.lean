import JSP300.SieveSquare
import Mathlib.Data.Nat.ModEq

namespace Erdos364.Sieve.Square

structure Row where
  m : ℕ
  bits : ℕ
  factor : ℕ

def Row.valid (r : Row) : Bool :=
  if r.factor=0 then
    (List.range (r.m/2+1)).all fun i => r.bits.testBit ((i^2)%r.m)
  else 1 < r.factor && r.m % (r.factor^2) == 0

def walk (base : ℕ) : List Row → Bool
  | [] => true
  | r::rs => r.m==base && r.valid && walk (base+8) rs

theorem walk_sound {base i : ℕ} {rs : List Row} (h : walk base rs = true)
    (hi : i < rs.length) : ∃ r ∈ rs, r.m=8*i+base ∧ r.valid = true := by
  induction rs generalizing base i with
  | nil => simp at hi
  | cons r rs ih =>
    simp only [walk,Bool.and_eq_true,beq_iff_eq] at h
    cases i with
    | zero => exact ⟨r,List.mem_cons_self,by simpa using h.1.1,h.1.2⟩
    | succ i =>
      obtain ⟨s,hs,hm,hv⟩ := ih h.2 (i:=i) (by simpa using hi)
      exact ⟨s,List.mem_cons_of_mem _ hs,by omega,hv⟩

theorem Row.valid_square {r : Row} (hr : r.valid = true) (hm : 0 < r.m)
    (hs : Squarefree r.m) (x : ℕ) : r.factor=0 ∧ r.bits.testBit ((x^2)%r.m)=true := by
  unfold valid at hr
  split at hr
  · rename_i he
    refine ⟨he,?_⟩
    let i := x%r.m
    have hi : i < r.m := Nat.mod_lt _ hm
    rw [Nat.pow_mod]
    rcases le_or_gt i (r.m/2) with hg|hg
    · exact List.all_eq_true.mp hr i (List.mem_range.mpr (by omega))
    let j := r.m-i
    have hj : i+j=r.m := by unfold j; omega
    have he : j^2 % r.m = i^2 % r.m := by
      have hu : j^2+2*i*r.m=i^2+r.m^2 := by rw [← hj]; ring
      have h := congrArg (fun y => y%r.m) hu
      simpa only [Nat.add_mod,Nat.mul_mod_left,pow_two,Nat.mul_mod_right,
        add_zero,Nat.mod_mod] using h
    have h := List.all_eq_true.mp hr j (List.mem_range.mpr (by omega))
    rwa [he] at h
  · simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,sq] at hr
    have hh := Nat.isUnit_iff.mp (hs r.factor (Nat.dvd_of_mod_eq_zero hr.2))
    omega

variable {a u v w z : ℕ}

theorem Case.coprime (h : Case a u v w z) : v.Coprime z := by
  have he : a+1 = (a-1)+2 := by have := h.large; omega
  have hg : (a-1).Coprime (a+1) := by
    rw [he,Nat.coprime_self_add_right,Nat.coprime_two_right]
    have := h.large
    have := h.even
    exact ⟨(a-1)/2,by omega⟩
  have hv : v ∣ a-1 := by rw [h.left.eq]; exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 3≠0)) _
  have hz : z ∣ a+1 := by rw [h.right.eq]; exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 3≠0)) _
  exact (hg.of_dvd_left hv).of_dvd_right hz

theorem Case.residues (h : Case a u v w z) :
    (w*z^2)^2 % v = (2*z)%v ∧ (u*v^2)^2 % z = ((z-1)*2*v)%z := by
  constructor
  · rw [show (w*z^2)^2 = w^2*z^3*z by ring,h.eq,add_mul]
    have hv : v ∣ u^2*v^3*z := dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self v (by decide : 3≠0)) _) _
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hv,zero_add,Nat.mod_mod]
  · have hp := h.right.bpos
    apply Nat.ModEq.add_right_cancel' (2*v)
    rw [show (u*v^2)^2+2*v = (u^2*v^3+2)*v by ring,← h.eq,
      show (z-1)*2*v+2*v=z*2*v by
        rw [← add_mul,← show (z-1+1)*2=(z-1)*2+2 by ring,Nat.sub_add_cancel hp]]
    exact (Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_pow_self z (by decide : 3≠0)) _) _)).trans
        (Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (dvd_mul_right z _) _)).symm

def rowCheck (r s : Row) : Bool :=
  r.factor != 0 || s.factor != 0 || r.m.gcd s.m != 1 ||
    !(r.bits.testBit ((2*s.m)%r.m)) || !(s.bits.testBit (((s.m-1)*2*r.m)%s.m)) ||
    check r.m s.m

theorem rowCheck_sound {r s : Row} (hr : r.valid=true) (hs : s.valid=true)
    (h : Case a u r.m w s.m) (ok : rowCheck r s=true) : False := by
  obtain ⟨he,hl⟩ := Row.valid_square hr h.left.bpos h.left.sf (w*s.m^2)
  obtain ⟨hf,hq⟩ := Row.valid_square hs h.right.bpos h.right.sf (u*r.m^2)
  rw [h.residues.1] at hl
  rw [h.residues.2] at hq
  exact check_sound h (by simpa [rowCheck,he,hf,hl,hq,h.coprime.gcd_eq_one] using ok)

def blocks (T base : ℕ) (left right : List Row) : Bool :=
  T ≤ 8*left.length && T ≤ 8*right.length &&
    walk base left && walk ((base+2)%8) right &&
    left.all fun r => right.all (rowCheck r)

theorem blocks_sound {T base : ℕ} {left right : List Row}
    (ok : blocks T base left right = true) (h : Case a u v w z)
    (hv : v ≤ T) (hz : z ≤ T) (he : v%8=base) : False := by
  simp only [blocks,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩ := ok
  have h6 := h.odd
  obtain ⟨r,hr,hm,hv'⟩ := walk_sound (i:=v/8) h3 (by omega)
  obtain ⟨s,hs,hn,hz'⟩ := walk_sound (i:=z/8) h4 (by omega)
  have hm' : r.m = v := by omega
  have h8 := h.mod_eight
  have hn' : s.m = z := by omega
  exact rowCheck_sound hv' hz' (a:=a) (u:=u) (w:=w) (by rwa [hm',hn'])
    (List.all_eq_true.mp (List.all_eq_true.mp h5 r hr) s hs)

theorem head_of_blocks {T : ℕ} {l1 l3 l5 l7 : List Row}
    (h1 : blocks T 1 l1 l3 = true) (h3 : blocks T 3 l3 l5 = true)
    (h5 : blocks T 5 l5 l7 = true) (h7 : blocks T 7 l7 l1 = true) : Head T := by
  intro a u v w z h hv hz
  have ho := h.odd
  rcases (show v%8=1 ∨ v%8=3 ∨ v%8=5 ∨ v%8=7 by omega) with he|he|he|he
  · exact blocks_sound h1 h hv hz he
  · exact blocks_sound h3 h hv hz he
  · exact blocks_sound h5 h hv hz he
  · exact blocks_sound h7 h hv hz he

end Erdos364.Sieve.Square
