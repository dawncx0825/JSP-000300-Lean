import JSP300.FormB15A1X0H0
import JSP300.FormB15A1X0H1
import JSP300.FormB15A1X0H2
import JSP300.FormB15A3X0H0
import JSP300.FormB15A3X0H1
import JSP300.FormB15A3X0H2
import JSP300.SieveThreshold
import JSP300.ThreeTight

namespace Erdos364.Fraction.FormB15
open Sieve.Approx.Band
private def R : Task := ⟨15,156528,29710560942849126597578982,88016,156473,4294967296,96⟩

private theorem row1x0 (hp : Lattice.Primitive 1 0 15) : R.Row 1 0 :=
  R.row (flip:=true) (u:=⟨1,0⟩) (v:=⟨0,1⟩) (p:=⟨1,0⟩) (q:=⟨0,1⟩) (by decide) hp
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    FormB15A1X0H0.verified FormB15A1X0H1.verified FormB15A1X0H2.verified

private theorem row3x0 (hp : Lattice.Primitive 3 0 5) : R.Row 3 0 :=
  R.row (flip:=true) (u:=⟨9,0⟩) (v:=⟨0,3⟩) (p:=⟨3,0⟩) (q:=⟨0,3⟩) (by decide) hp
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    FormB15A3X0H0.verified FormB15A3X0H1.verified FormB15A3X0H2.verified

private theorem complete : R.Complete := by
  intro a x y ha hx hs hy he hp
  have h : a ≤ 4 := Task.reduced_bound ha hx hs hy he (by decide) (by decide)
  change a*y-x^2=(15:ℤ) at he
  interval_cases a
  · have hxb : x ≤ 0 := by omega
    interval_cases x
    · have eq : y = 15 := by norm_num at he; omega
      subst y
      exact row1x0 hp
  · have hxb : x ≤ 1 := by omega
    interval_cases x
    · norm_num at he; omega
    · have eq : y = 8 := by norm_num at he; omega
      subst y
      obtain ⟨i,j,k,hp⟩ := hp
      omega
  · have hxb : x ≤ 1 := by omega
    interval_cases x
    · have eq : y = 5 := by norm_num at he; omega
      subst y
      exact row3x0 hp
    · norm_num at he; omega
  · have hxb : x ≤ 2 := by omega
    interval_cases x
    · norm_num at he; omega
    · have eq : y = 4 := by norm_num at he; omega
      subst y
      obtain ⟨i,j,k,hp⟩ := hp
      omega
    · norm_num at he; omega

theorem checked (budget : Three.Budget) : Lift.Tail 15 (threshold 15) (Sieve.Mid.limit 15) := by
  intro n a c d ht f u _ hd
  have h := Three.tight budget ht f (by decide) (by decide)
  rw [show Three.limit 15 = R.H by decide +kernel] at h
  rw [show threshold 15 = R.T by decide +kernel] at hd
  exact R.tail budget (by decide +kernel) complete ht f u h hd
#print axioms checked
end Erdos364.Fraction.FormB15
