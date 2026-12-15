import JSP300.Basis

namespace Erdos364.Lattice
open Zsqrtd

variable {D a c : ℤ} {g u v : Zsqrtd D} {e : ℕ}

def layerOK (a : ℤ) (g u : Zsqrtd D) (e : ℕ) : Bool :=
  (List.range (e+1)).all fun i =>
    let w := u*g^i
    w.re % (a^i) == 0 && w.im % (a^i) == 0

theorem layer_sound (h : layerOK a g u e = true) : Layer a g u e := by
  intro i hi
  have hh := List.all_eq_true.mp h i (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true,beq_iff_eq] at hh
  obtain ⟨r,hr⟩ := Int.dvd_of_emod_eq_zero hh.1
  obtain ⟨s,hs⟩ := Int.dvd_of_emod_eq_zero hh.2
  refine ⟨⟨r,s⟩,?_⟩
  rw [← Int.cast_pow]
  apply Zsqrtd.ext <;> simp only [hr,hs,re_mul,im_mul,intCast_val,mul_zero,zero_mul,add_zero]

def indexOK (a : ℤ) (g : Zsqrtd D) (e : ℕ) (u v : Zsqrtd D) : Bool :=
  layerOK a (star g) u e && layerOK a (star g) v e &&
    (det2 u v == a^e || det2 u v == -(a^e))

theorem index_sound (ha : 0 < a) (hp : Primitive a g.re c) (hn : g.norm = a*c)
    (h : indexOK a g e u v = true) : IsBasis a g e u v := by
  simp only [indexOK,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  exact ⟨mem_power ha hp hn rfl (layer_sound h.1.1),
    mem_power ha hp hn rfl (layer_sound h.1.2),h.2⟩

end Erdos364.Lattice
