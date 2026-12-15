import JSP300.ThreeMask
import JSP300.FractionRange

namespace Erdos364.Fraction.Plan
open Long Zsqrtd Erdos364.Lattice

variable {D : ℤ} (P : Plan D) {x y : Zsqrtd D}

theorem mask_safe {w : ℕ} (ok : Three.Mask.valid P.a P.u P.v x y w = true) :
    P.Safe x y (Three.Mask.accept w) := by
  intro g s C j k ha hn hb hx hy hs _ _ hr
  exact Three.Mask.sound ha hn hb hx hy hs hr ok

theorem cone {w n : ℕ}
    (g : gramOK P.a 3 x y = true) (ha : 0 < (Long.chart P.a 3 x y).a)
    (hc : 0 < (Long.chart P.a 3 x y).c)
    (h : Three.Mask.valid P.a P.u P.v x y w = true)
    (hl : (P.cap/(Long.chart P.a 3 x y).a).sqrt = n)
    (parts : P.Slice (Three.Mask.accept w) x y 1 n) : P.Cone x y :=
  ⟨g,ha,hc,_,P.mask_safe h,by rwa [hl]⟩

end Erdos364.Fraction.Plan
#print axioms Erdos364.Fraction.Plan.cone
