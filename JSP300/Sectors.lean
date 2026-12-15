import JSP300.Basis
import JSP300.Forms

namespace Erdos364.Long
open Zsqrtd Erdos364.Lattice
variable {D a c : ℤ} {g u v z : Zsqrtd D} {e : ℕ}

def Sector (u v x y : Zsqrtd D) : Prop :=
  (x = u ∧ y = u+v) ∨ (x = u+v ∧ y = v) ∨ (x = v ∧ y = -u)

lemma Sector.mem {I : Ideal (Zsqrtd D)} (hu : u ∈ I) (hv : v ∈ I)
    {x y : Zsqrtd D} (hs : Sector u v x y) : x ∈ I ∧ y ∈ I := by
  rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨hu,I.add_mem hu hv⟩
  · exact ⟨I.add_mem hu hv,hv⟩
  · exact ⟨hv,I.neg_mem hu⟩

lemma signed_half {m n : ℤ} (h : z = lin u v m n) (hz : z ≠ 0) :
    ∃ i l : ℤ, (0 < l ∨ (l = 0 ∧ 0 < i)) ∧
      (z = lin u v i l ∨ z = -lin u v i l) := by
  have hne : m ≠ 0 ∨ n ≠ 0 := by
    by_contra! he
    exact hz (by simp [h,lin,he.1,he.2])
  by_cases hp : 0 < n ∨ (n = 0 ∧ 0 < m)
  · exact ⟨m,n,hp,Or.inl h⟩
  · refine ⟨-m,-n,by omega,Or.inr ?_⟩
    rw [h]; simp only [lin, Int.cast_neg]; ring

lemma split_half {m n : ℤ} (hp : 0 < n ∨ (n = 0 ∧ 0 < m)) (u v : Zsqrtd D) :
    ∃ x y : Zsqrtd D, ∃ j k : ℕ, Sector u v x y ∧ 0 < j ∧
      lin u v m n = lin x y j k := by
  by_cases h : n < m
  · refine ⟨u,u+v,(m-n).toNat,n.toNat,Or.inl ⟨rfl,rfl⟩,by omega,?_⟩
    rw [Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega)]
    unfold lin; push_cast; ring
  by_cases hm : 0 < m
  · refine ⟨u+v,v,m.toNat,(n-m).toNat,Or.inr (Or.inl ⟨rfl,rfl⟩),by omega,?_⟩
    rw [Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega)]
    unfold lin; push_cast; ring
  refine ⟨v,-u,n.toNat,(-m).toNat,Or.inr (Or.inr ⟨rfl,rfl⟩),by omega,?_⟩
  rw [Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega)]
  unfold lin; push_cast; ring

lemma primitive_coords {I : Ideal (Zsqrtd D)} (hz : PrimitiveVector I z)
    (hu : u ∈ I) (hv : v ∈ I) {j k : ℕ}
    (h : z = lin u v j k ∨ z = -lin u v j k) : j.Coprime k := by
  let r := j.gcd k
  obtain ⟨p,hp⟩ := (show r ∣ j from Nat.gcd_dvd_left j k)
  obtain ⟨q,hq⟩ := (show r ∣ k from Nat.gcd_dvd_right j k)
  have hm : lin u v p q ∈ I := I.add_mem (I.mul_mem_left _ hu) (I.mul_mem_left _ hv)
  have he : lin u v j k = (r:Zsqrtd D)*lin u v p q := by
    rw [hp,hq]; unfold lin; push_cast; ring
  have hd : (r:ℤ) ∣ 1 := by
    rcases h with h|h
    · exact hz.2 r _ hm (by rw [h,he,Int.cast_natCast])
    · exact hz.2 r _ (I.neg_mem hm) (by rw [h,he,Int.cast_natCast,mul_neg])
  have hh : r ∣ 1 := by exact_mod_cast hd
  exact Nat.eq_one_of_dvd_one hh

theorem sectors (hb : IsBasis a g e u v) (ha : 0 < a) (hn : g.norm = a*c)
    (hz : PrimitiveVector ((J a g)^e) z) :
    ∃ x y : Zsqrtd D, ∃ j k : ℕ, Sector u v x y ∧ 0 < j ∧ j.Coprime k ∧
      (z = lin x y j k ∨ z = -lin x y j k) := by
  have hne : z ≠ 0 := by
    intro he
    have h := hz.2 0 z hz.1 (by simp [he])
    simp at h
  obtain ⟨m,n,h⟩ := hb.span ha hn hz.1
  obtain ⟨i,l,hp,he⟩ := signed_half h hne
  obtain ⟨x,y,j,k,hs,hj,hxy⟩ := split_half hp u v
  rw [hxy] at he
  obtain ⟨hx,hy⟩ := Sector.mem hb.left hb.right hs
  exact ⟨x,y,j,k,hs,hj,primitive_coords hz hx hy he,he⟩

end Erdos364.Long
