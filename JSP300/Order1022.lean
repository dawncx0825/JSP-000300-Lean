import JSP300.Cover
import JSP300.Index

namespace Erdos364.Order1022
open Zsqrtd Erdos364.Long Erdos364.Lattice
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

abbrev R := Zsqrtd (-1022)
def g : R := ⟨2,1⟩
def u : R := ⟨330,3⟩
def v : R := ⟨401,-56⟩
def s : R := ⟨-69,-6⟩

private theorem hn : g.norm = 27*38 := by decide +kernel
private theorem hp : Primitive 27 g.re 38 := ⟨-1,7,0,by decide +kernel⟩

theorem basis : IsBasis 27 g 3 u v :=
  index_sound (by decide) hp hn (by decide +kernel)

theorem short : s ∈ (J 27 (star g))^2 := by
  apply mem_power (g := star g) (by decide) hp (by rw [norm_conj,hn]) rfl
  rw [star_star]
  exact layer_sound (by decide +kernel)

private theorem run :
    cover 27 3 60 10249935337 (fun m => m == 29527189) (quadForm 27 s) u v = true := by
  decide +kernel

/-- With the indicated short vector, exhaust the entire long lattice up to
the height cap, including both signs and all boundary rays. -/
theorem classify {t : R} {m : ℕ}
    (ht : PrimitiveVector ((J 27 g)^3) t) (hm : t.norm = 27^3*m)
    (hcap : m^2*57^3 ≤ 2^114/1022^3+1)
    (hr : (t^2*s^3).re = 27^6 ∨ (t^2*s^3).re = -(27^6)) :
    m = 29527189 := by
  have hle : m ≤ 10249935337 := by
    by_contra! h
    have := Nat.pow_le_pow_left (show 10249935338 ≤ m from h) 2
    omega
  exact of_decide_eq_true (by
    simpa using quad_cover (by decide) hn basis run ht short hm hle hr)

theorem attained :
    let t : R := ⟨662353,11807⟩
    t.norm = 27^3*29527189 ∧ s.norm = 27^2*57 ∧ (t^2*s^3).re = 27^6 ∧
    layerOK 27 (star g) t 3 = true ∧
    (29527189:ℕ)^2*57^3-1 = 161461422688535037152 := by decide +kernel

end Erdos364.Order1022
