import JSP300.SieveBatch

namespace Erdos364.Sieve.Weighted
open Zsqrtd Erdos364.Lattice Erdos364.Long

def cGate (b c : ℕ) : Bool := c % 2 == 1 && b.gcd c == 1
def dGate (b d : ℕ) : Bool := d % 4 == 1 && (b%2 != 0 || d%8 == 1) && b.gcd d == 1

private theorem mod8 {c d n : ℕ} (hn : c^2*d^3 = n+1) (h4 : 4 ∣ n) :
    c%2=1 ∧ d%4=1 ∧ (8 ∣ n → d%8=1) := by
  have aux : ∀ x y : Fin 8, (x.val^2*y.val^3)%8=1 ∨ (x.val^2*y.val^3)%8=5 →
      x.val%2=1 ∧ y.val%4=1 ∧ ((x.val^2*y.val^3)%8=1 → y.val=1) := by decide +kernel
  have h := aux ⟨c%8,by omega⟩ ⟨d%8,by omega⟩
  have he : (c%8)^2*(d%8)^3%8=(n+1)%8 := by
    rw [← hn,Nat.mul_mod,Nat.mul_mod (c^2),← Nat.pow_mod,← Nat.pow_mod]
  dsimp only at h
  rw [he] at h
  specialize h (by omega)
  omega

theorem gates {b c d : ℕ} (hbad : allowed b c d ≠ true) :
    cGate b c = true ∧ dGate b d = true := by
  let n := c^2*d^3-1
  have h : 1<n ∧ 4 ∣ n ∧ b^3 ∣ n := by
    by_contra h'
    apply hbad
    exact ite_eq_right h'
  have hn : c^2*d^3 = n+1 := by unfold n at *; omega
  obtain ⟨hc,hd,he⟩ := mod8 hn h.2.1
  have hb : b ∣ n := dvd_trans (dvd_pow_self _ (by decide : 3≠0)) h.2.2
  have hc' : c ∣ n+1 := by rw [← hn]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2≠0)) _
  have hd' : d ∣ n+1 := by rw [← hn]; exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 3≠0)) _
  have hr : b%2 ≠ 0 ∨ d%8=1 := by
    by_cases hb' : b%2=0
    · right
      exact he (dvd_trans (pow_dvd_pow_of_dvd (Nat.dvd_of_mod_eq_zero hb') 3) h.2.2)
    · exact Or.inl hb'
  simp only [cGate,dGate,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq]
  exact ⟨⟨hc,(((consecutive_coprime n).of_dvd_left hb).of_dvd_right hc').gcd_eq_one⟩,
    ⟨⟨hd,hr⟩,(((consecutive_coprime n).of_dvd_left hb).of_dvd_right hd').gcd_eq_one⟩⟩

def dCut (bound cut : ℕ) : ℕ := Nat.nthRoot 3 (bound/(cut+1)^2)

def run (a x : ℤ) (b cut : ℕ) (cert : Certificate (-(b:ℤ))) : Bool :=
  let g := (⟨x,1⟩ : Zsqrtd (-(b:ℤ)))
  let bound := limit b
  indexOK a g 3 cert.tu cert.tv && indexOK a (star g) 2 cert.su cert.sv &&
    shortCover a 3 cut (fun w m =>
      !cGate b m || Long.cover a 2 cert.fuel (Nat.nthRoot 3 (bound/m^2)) (allowed b m)
        (cubeForm a w) cert.su cert.sv) cert.tu cert.tv &&
    shortCover a 2 (dCut bound cut) (fun w m =>
      !dGate b m || Long.cover a 3 cert.fuel (Nat.nthRoot 2 (bound/m^3)) (fun l => allowed b l m)
        (quadForm a w) cert.tu cert.tv) cert.su cert.sv

theorem sound {a x C : ℤ} {b cut : ℕ} {cert : Certificate (-(b:ℤ))}
    (ha : 0 < a) (hp : Primitive a x C) (heq : a*C-x^2=b)
    (ok : run a x b cut cert = true) : FineRow b a x := by
  intro c d hc hd hb hv
  by_contra hbad
  obtain ⟨cg,dg⟩ := gates hbad
  obtain ⟨t,s,ht,hs,hnt,hns,hr⟩ := hv
  let g := (⟨x,1⟩ : Zsqrtd (-(b:ℤ)))
  have hn : g.norm = a*C := by
    rw [Zsqrtd.norm_def]
    change x*x - -(b:ℤ)*1*1 = a*C
    linear_combination -heq
  simp only [run,Bool.and_eq_true] at ok
  have hbt := index_sound ha hp hn ok.1.1.1
  have hn' : (star g).norm = a*C := by rw [norm_conj,hn]
  have hbs := index_sound (g := star g) ha hp hn' ok.1.1.2
  apply hbad
  rcases le_or_gt c cut with h|h
  · obtain ⟨w,hw,he,hcheck⟩ := short_sound ha hn hbt ok.1.2 ht hnt h
    simp only [cg,Bool.not_true,Bool.false_or] at hcheck
    have hl : d ≤ Nat.nthRoot 3 (limit b/c^2) := by
      rw [Nat.le_nthRoot_iff (by decide),Nat.le_div_iff_mul_le (by positivity),Nat.mul_comm]
      exact hb
    apply cube_cover ha hn hbs hcheck hw hs hns hl
    left
    rcases he with he|he
    · rwa [← he]
    · rwa [he,neg_sq] at hr
  · have hcut : d ≤ dCut (limit b) cut := by
      rw [dCut,Nat.le_nthRoot_iff (by decide),Nat.le_div_iff_mul_le (by positivity),Nat.mul_comm]
      exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _)).trans hb
    obtain ⟨w,hw,he,hcheck⟩ := short_sound ha hn' hbs ok.2 hs hns hcut
    simp only [dg,Bool.not_true,Bool.false_or] at hcheck
    have hl : c ≤ Nat.nthRoot 2 (limit b/d^3) := by
      rw [Nat.le_nthRoot_iff (by decide),Nat.le_div_iff_mul_le (by positivity)]
      exact hb
    apply quad_cover ha hn hbt hcheck ht hw hnt hl
    rcases he with he|he
    · exact Or.inl (by rwa [← he])
    · rw [he,show (-w)^3 = -(w^3) by ring,mul_neg,re_neg] at hr
      exact Or.inr (by omega)

end Erdos364.Sieve.Weighted
