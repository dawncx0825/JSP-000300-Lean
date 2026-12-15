import JSP300.Remaining
import JSP300.FractionScan
import JSP300.LiftJump
import JSP300.CubicBridge
import JSP300.FractionMirror

namespace Erdos364.Fraction
open Long Erdos364.Lattice Zsqrtd

structure Task where
  b : ℕ
  T : ℕ
  H : ℕ
  C : ℕ
  L : ℕ
  W : ℕ
  fuel : ℕ

namespace Task
variable (R : Task)

def accept (c : ℕ) : Bool :=
  c.gcd (2*R.b) == 1 && (Lift.choose R.b c || (R.b % 3 != 0 && c ≤ R.L))

def valid : Bool :=
  R.H < (R.C+1)^2*(R.T+1)^3 && Lift.rare R.b < (R.L+1)^2*(R.T+1)^3 &&
  R.H*R.b^3 ≤ 2^114

def plan (a : ℤ) (u v : Three.Vec R.b) (flip : Bool := false) : Plan (-(R.b:ℤ)) :=
  ⟨a,R.T,R.H,R.C,R.W,R.fuel,u,v,R.accept,flip⟩

def Row (a x : ℤ) :=
  ∀ c d : ℕ, 0 < c → c ≤ R.C → R.accept c = true → R.T < d → c^2*d^3 ≤ R.H →
    HasPair a (⟨x,1⟩ : Three.Vec R.b) c d → False

theorem row {flip : Bool} {a x Y : ℤ} {u v p q : Three.Vec R.b}
    (ha : 0 < a) (hp : Primitive a x Y) (he : a*Y-x^2=R.b)
    (hflip : flip = true → x=0 ∨ 2*x=a)
    (htb : indexOK a (⟨x,1⟩ : Three.Vec R.b) 3 u v = true)
    (hsb : indexOK a (star (⟨x,1⟩ : Three.Vec R.b)) 2 p q = true)
    (h1 : (R.plan a p q flip).Cone u (u+v)) (h2 : (R.plan a p q flip).Cone (u+v) v)
    (h3 : (R.plan a p q flip).Cone v (-u)) : R.Row a x := by
  intro c d hc hcap hacc hd hH hpair
  obtain ⟨t,s,ht,hs,hnt,hns,hr,hdir⟩ := orient (flip:=flip) hpair (fun h => same (hflip h))
  let g := (⟨x,1⟩ : Three.Vec R.b)
  have hn : g.norm = a*Y := by
    rw [Zsqrtd.norm_def]
    change x*x - -(R.b:ℤ)*1*1 = a*Y
    linear_combination -he
  have hn' : (star g).norm = a*Y := by rw [norm_conj,hn]
  exact (R.plan a p q flip).impossible ha hn (index_sound ha hp hn htb)
    (index_sound (g:=star g) ha hp hn' hsb) ht hs hnt hns hr hc hcap hacc hd hH hdir h1 h2 h3

def Complete :=
  ∀ a x y : ℤ, 0 < a → 0 ≤ x → 2*x ≤ a → a ≤ y → a*y-x^2 = R.b →
    Primitive a x y → R.Row a x

theorem tail (budget : Three.Budget) (hv : R.valid = true)
    (all : R.Complete) : Lift.Tail R.b R.T R.H := by
  intro n a c d ht f u hh hd
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
  obtain ⟨⟨hC,hL⟩,h114⟩ := hv
  have bound : n*R.b^3 ≤ 2^114 :=
    (Nat.mul_le_mul_right _ ((Nat.le_succ _).trans hh)).trans h114
  obtain ⟨w⟩ := toVectorCase (show Search n a R.b c d from ⟨ht.big,ht.four,f,u,bound⟩)
  have hX : 2*|w.X| ≤ w.A := by
    rw [← abs_of_pos (by decide : (0:ℤ) < 2),← abs_mul]
    exact abs_le.mpr w.size
  have hdet : w.A*w.C-|w.X|^2 = R.b := by rw [sq_abs,w.det]
  have hp : Primitive w.A |w.X| w.C := by
    rcases le_total 0 w.X with h|h
    · rw [abs_of_nonneg h]; exact w.prim
    · rw [abs_of_nonpos h]
      obtain ⟨i,j,k,he⟩ := w.prim
      exact ⟨i,-j,k,by linarith⟩
  have hcap {A M : ℕ} (hm : M < (A+1)^2*(R.T+1)^3) (hm' : n+1 ≤ M) : c ≤ A := by
    by_contra! hbad
    rw [u.eq] at hm'
    exact hm.not_ge ((Nat.mul_le_mul (Nat.pow_le_pow_left hbad 2)
      (Nat.pow_le_pow_left hd 3)).trans hm')
  have hc : c ∣ n+1 := by rw [u.eq]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
  have hb : R.b ∣ n := by rw [f.eq]; exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _
  have hcn := (consecutive_coprime n).symm.of_dvd_left hc
  have hcb := Nat.coprime_mul_iff_right.mpr
    ⟨hcn.of_dvd_right (dvd_trans (by decide : 2 ∣ 4) ht.four),hcn.of_dvd_right hb⟩
  have hacc : R.accept c = true := by
    simp only [accept,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq]
    refine ⟨hcb.gcd_eq_one,?_⟩
    rcases Lift.congruence ht f u with h|h
    · left
      have ho := (Lift.parity u.eq.symm ht.four).1
      unfold Lift.preferred at h
      simp only [Lift.choose,Bool.and_eq_true,bne_iff_ne,beq_iff_eq]
      exact ⟨ho,by split_ifs at h ⊢ <;> simpa only [Bool.or_eq_true,beq_iff_eq] using h⟩
    exact Or.inr ⟨h.1,hcap hL (Lift.rare_all budget ht f h.2)⟩
  exact all _ _ _ w.apos (abs_nonneg _) hX w.order hdet hp c d u.apos
    (hcap hC hh) hacc hd (u.eq.symm.le.trans hh)
    (Lattice.normalize w.unit ⟨w.t,w.s,w.tp,w.sp,w.nt,w.ns,w.realPart⟩)

end Task
end Erdos364.Fraction
#print axioms Erdos364.Fraction.Task.tail

namespace Erdos364.Fraction.Task
theorem reduced_bound {b : ℕ} {a x y m : ℤ}
    (ha : 0 < a) (hx : 0 ≤ x) (hs : 2*x ≤ a) (hy : a ≤ y)
    (he : a*y-x^2=b) (hm : 0 ≤ m) (hb : 4*(b:ℤ) < 3*(m+1)^2) : a ≤ m := by
  by_contra! hbad
  have h1 := pow_le_pow_left₀ (show 0 ≤ 2*x by omega) hs 2
  have h2 := mul_le_mul_of_nonneg_left hy ha.le
  have h3 := pow_le_pow_left₀ (show 0 ≤ m+1 by omega) (show m+1 ≤ a by omega) 2
  linarith only [he,hb,h1,h2,h3]
end Erdos364.Fraction.Task
