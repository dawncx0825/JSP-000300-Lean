import JSP300.FractionCover
import JSP300.ThreeScan
import JSP300.Pair

namespace Erdos364.Fraction
open Long Zsqrtd Erdos364.Lattice

/-- The basis of the long vector is fixed for a reduced form.
The short vector lies in one of three oriented cones. -/
structure Plan (D : ℤ) where
  a : ℤ
  T : ℕ
  H : ℕ
  cap : ℕ
  W : ℕ
  fuel : ℕ
  u : Zsqrtd D
  v : Zsqrtd D
  accept : ℕ → Bool
  mirror : Bool

namespace Plan
variable {D : ℤ} (P : Plan D) {x y : Zsqrtd D}

abbrev Pick := ℕ → ℕ → Bool

def Safe (x y : Zsqrtd D) (pick : Pick) : Prop :=
  ∀ {g s : Zsqrtd D} {C : ℤ} {j k : ℕ}, 0 < P.a → g.norm = P.a*C →
    IsBasis P.a (star g) 2 P.u P.v → x ∈ (J P.a g)^3 → y ∈ (J P.a g)^3 →
    s ∈ (J P.a (star g))^2 → 0 < j →
    (P.mirror = true → 0 ≤ (lin x y j k).re * (lin x y j k).im) → ((lin x y j k)^2*s^3).re = P.a^6 → pick j k = true

def cell (pick : Pick) (x y : Zsqrtd D) (j k w : ℕ) : Option ℕ :=
  let c := (Long.chart P.a 3 x y).eval j k
  if pick j k && c ≤ P.cap && P.accept c && j.gcd k == 1 then
    let M := w%1099511627776
    if P.H < c^2*(M+1)^3 then
      sweep P.a P.T M P.W P.fuel (lin x y j k) P.u P.v (w/1099511627776)
    else none
  else some w

def run (pick : Pick) (x y : Zsqrtd D) (i n : ℕ) : ℕ → Option ℕ :=
  let q := Long.chart P.a 3 x y
  Three.feed (fun j => Three.feed (P.cell pick x y j) 0 (Nat.sqrt ((P.cap-q.a*j^2)/q.c)+1)) i n

def Slice (pick : Pick) (x y : Zsqrtd D) (i n : ℕ) : Prop :=
  ∀ j k, i ≤ j → j < i+n → (Long.chart P.a 3 x y).eval j k ≤ P.cap →
    ∃ w z, P.cell pick x y j k w = some z

theorem checked {pick : Pick} {i n w z : ℕ} (hc : 0 < (Long.chart P.a 3 x y).c)
    (ok : P.run pick x y i n w = some z) : P.Slice pick x y i n := by
  intro j k h1 h2 h3
  obtain ⟨a,b,ha⟩ := Three.feed_sound ok h1 h2
  apply Three.feed_sound ha (Nat.zero_le _)
  rw [Nat.zero_add,Nat.lt_succ_iff,Nat.le_sqrt',Nat.le_div_iff_mul_le hc,Nat.mul_comm]
  unfold Long.Norm.eval at h3
  omega

theorem join {pick : Pick} {i n m : ℕ} (h : P.Slice pick x y i n) (g : P.Slice pick x y (i+n) m) :
    P.Slice pick x y i (n+m) := by
  intro j k h1 h2 h3
  rcases lt_or_ge j (i+n) with h4|h4
  · exact h j k h1 h4 h3
  exact g j k h4 (by omega) h3

def Cone (x y : Zsqrtd D) : Prop :=
  let q := Long.chart P.a 3 x y
  gramOK P.a 3 x y = true ∧ 0 < q.a ∧ 0 < q.c ∧
    ∃ pick, P.Safe x y pick ∧ P.Slice pick x y 1 (P.cap / q.a).sqrt

theorem impossible {u v g t s : Zsqrtd D} {C : ℤ} {c d : ℕ}
    (ha : 0 < P.a) (hn : g.norm = P.a*C)
    (htb : IsBasis P.a g 3 u v) (hsb : IsBasis P.a (star g) 2 P.u P.v)
    (ht : PrimitiveVector ((J P.a g)^3) t) (hs : PrimitiveVector ((J P.a (star g))^2) s)
    (hnt : t.norm = P.a^3*c) (hns : s.norm = P.a^2*d) (hr : (t^2*s^3).re = P.a^6)
    (_hc : 0 < c) (hcap : c ≤ P.cap) (hacc : P.accept c = true)
    (hd : P.T < d) (hH : c^2*d^3 ≤ P.H)
    (hdir : P.mirror = true → 0 ≤ t.re*t.im)
    (h1 : P.Cone u (u+v)) (h2 : P.Cone (u+v) v) (h3 : P.Cone v (-u)) : False := by
  obtain ⟨x,y,j,k,hsec,hj,hp,he⟩ := sectors htb ha hn ht
  obtain ⟨hx,hy⟩ := Sector.mem htb.left htb.right hsec
  obtain ⟨hg,hx',hy',pick,safe,hsl⟩ : P.Cone x y := by
    rcases hsec with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h1
    · exact h2
    · exact h3
  have hq := (gram_sound hg).value ha he hnt
  have hle := hq.le.trans hcap
  have hj' := (coords_le hx' hy' hle).1
  obtain ⟨w,z,ok⟩ := hsl j k hj (by omega) hle
  have hreal : ((lin x y j k)^2*s^3).re = P.a^6 := by
    rcases he with he|he
    · rwa [← he]
    · rwa [he,neg_sq] at hr
  have hdir' : P.mirror = true → 0 ≤ (lin x y j k).re * (lin x y j k).im := by
    rcases he with he|he
    · rwa [← he]
    · simpa only [he,re_neg,im_neg,neg_mul_neg] using hdir
  have hpass := safe ha hn hsb hx hy hs.1 hj hdir' hreal
  simp only [cell,hpass,hq,hcap,hacc,hp.gcd_eq_one,beq_self_eq_true,decide_true,
    Bool.and_self,ite_true] at ok
  split at ok
  case isFalse => contradiction
  rename_i hM
  have hm : d ≤ w%1099511627776 := by
    by_contra! hh
    exact hM.not_ge ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh 3)).trans hH)
  have hw : lin x y j k ∈ (J P.a g)^3 :=
    Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_left _ _ hy)
  exact sweep_sound ha hn hsb hw hs hns hd hm (Or.inl hreal) ok

end Plan
end Erdos364.Fraction
#print axioms Erdos364.Fraction.Plan.impossible
