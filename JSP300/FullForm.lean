import JSP300.Pair

namespace Erdos364.FullForm
open Zsqrtd Erdos364.Long Erdos364.Lattice
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
abbrev R := Zsqrtd (-524147)
def g : R := ⟨2,1⟩

def cert : Certificate (-524147) :=
  ⟨⟨412679,346⟩,⟨-335973,619⟩,⟨3591,2⟩,⟨-37634,123⟩,20⟩

theorem run : pair 719 g (2^114/524147^3+1) (fun _ _ => false) cert = true := by
  decide +kernel

theorem impossible {t s : R} {c d : ℕ} (hc : 0 < c) (hd : 0 < d)
    (hb : c^2*d^3 ≤ 2^114/524147^3+1)
    (ht : PrimitiveVector ((J 719 g)^3) t) (hs : PrimitiveVector ((J 719 (star g))^2) s)
    (hnt : t.norm = 719^3*c) (hns : s.norm = 719^2*d)
    (hr : (t^2*s^3).re = 719^6) : False := by
  have hp : Primitive 719 g.re 729 := ⟨-1,180,0,by decide +kernel⟩
  have hn : g.norm = 719*729 := by decide +kernel
  have h := pair_sound (by decide) hp hn hc hd hb ht hs hnt hns hr run
  contradiction

end Erdos364.FullForm
