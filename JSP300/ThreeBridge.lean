import JSP300.ThreeGateR
import JSP300.ThreePrincipal
import JSP300.ThreeScan
import JSP300.SieveApproxGeneral

namespace Erdos364.Three
open Sieve.Approx.Band

variable {n a b c d D H : ℕ} {g : Gate b}

theorem join_head_tail (h : Triple n) (f : Rep n a b) (u : Rep (n+1) c d)
    (hl : 2 ≤ b) (hu : b ≤ 3) (hH : n+1 ≤ H)
    (huH : H ≤ Sieve.Mid.limit b) (h114 : H*b^3 ≤ 2^114)
    (hgate : ∀ t s : Vec b, Principal c d t s → D < d → g (D+1) c t = true)
    (hD : 0 < D) (head : GenericHead b D) (tail : Tail b D H g) :
    False := by
  rcases le_or_gt d D with hd|hd
  · exact head h f u (hH.trans huH) hd
  have he : n*b^3 ≤ 2^114 :=
    (Nat.mul_le_mul_right _ ((Nat.le_succ _).trans hH)).trans h114
  obtain ⟨x,y,hm⟩ := principal hu (show Search n a b c d from ⟨h.big,h.four,f,u,he⟩)
  obtain ⟨t,s,hp,hx,hy,hz⟩ := hm.orient hl (by omega)
  have hc : c ∣ n+1 := by rw [u.eq]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
  have hb : b ∣ n := by rw [f.eq]; exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _
  have hcn := (consecutive_coprime n).symm.of_dvd_left hc
  have hcb := Nat.coprime_mul_iff_right.mpr
    ⟨hcn.of_dvd_right (dvd_trans (by decide : 2 ∣ 4) h.four),hcn.of_dvd_right hb⟩
  exact tail u.apos hd (u.eq.symm.le.trans hH) hx hy hz hp.pt hp.ps hp.nt hp.ns hp.re
    hcb (hgate _ _ hp hd)

theorem exclude_two (hb : Budget) (hD : 0 < D)
    (head : GenericHead 2 D) (tail : Tail 2 D (2^105) gate)
    (h : Triple n) (f : Rep n a 2) (u : Rep (n+1) c d) : False := by
  have hh : n+1 ≤ 2^105 := (show n+1 ≤ 2^(bits2 a n) from height_two hb h f).trans
    (by unfold bits2; split_ifs <;> decide)
  exact join_head_tail h f u le_rfl (by decide) hh (by decide +kernel) (by decide)
    (fun _ _ hp hd => gate_sound hb h f hp.nt hp.ns hp.re u.eq.symm hd) hD head tail

theorem exclude_three (hb : Budget) (hD : 0 < D)
    (head : GenericHead 3 D) (tail : Tail 3 D (2^92) gate3)
    (h : Triple n) (f : Rep n a 3) (u : Rep (n+1) c d) : False := by
  have hh : n+1 ≤ 2^92 := (show n+1 ≤ 2^(bits3 a) from height_three hb h f).trans
    (by unfold bits3; split <;> decide)
  exact join_head_tail h f u (by decide) le_rfl hh (by decide +kernel) (by decide)
    (fun _ _ hp hd => gate3_sound hb h f hp.nt hp.re u.eq.symm hd) hD head tail

end Erdos364.Three
