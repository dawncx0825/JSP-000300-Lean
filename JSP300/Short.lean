import JSP300.Cover
import Mathlib.Data.Nat.Sqrt

namespace Erdos364.Long
open Zsqrtd Erdos364.Lattice
variable {D a c : ℤ} {g u v z : Zsqrtd D} {e m cut : ℕ}
  {ok : Zsqrtd D → ℕ → Bool}

/-- Enumerate primitive coordinates of a half-open cone. The Gram entries
and positivity checks validate the two coordinate cutoffs. -/
def shortTest (a : ℤ) (e cut : ℕ) (ok : Zsqrtd D → ℕ → Bool)
    (x y : Zsqrtd D) : Bool :=
  let q := chart a e x y
  gramOK a e x y && decide (0 < q.a) && decide (0 < q.c) &&
    (List.range ((cut/q.a).sqrt+1)).all fun j =>
      j == 0 || (List.range ((cut/q.c).sqrt+1)).all fun k =>
        let n := q.eval j k
        n > cut || j.gcd k != 1 || ok (lin x y j k) n

def shortCover (a : ℤ) (e cut : ℕ) (ok : Zsqrtd D → ℕ → Bool)
    (u v : Zsqrtd D) : Bool :=
  let run := shortTest a e cut ok
  run u (u+v) && run (u+v) v && run v (-u)

lemma coords_le {q : Norm} {j k : ℕ} (ha : 0 < q.a) (hc : 0 < q.c)
    (h : q.eval j k ≤ cut) :
    j ≤ (cut/q.a).sqrt ∧ k ≤ (cut/q.c).sqrt := by
  unfold Norm.eval at h
  rw [Nat.le_sqrt,Nat.le_sqrt,Nat.le_div_iff_mul_le ha,Nat.le_div_iff_mul_le hc]
  rw [Nat.mul_comm _ q.a,Nat.mul_comm _ q.c]
  simp only [sq] at h
  omega

theorem short_sound (ha : 0 < a) (hn : g.norm = a*c) (hb : IsBasis a g e u v)
    (hr : shortCover a e cut ok u v = true)
    (hz : PrimitiveVector ((J a g)^e) z)
    (hval : z.norm = a^e*m) (hm : m ≤ cut) :
    ∃ w ∈ (J a g)^e, (z = w ∨ z = -w) ∧ ok w m = true := by
  obtain ⟨x,y,j,k,hs,hj,hp,he⟩ := sectors hb ha hn hz
  have ho : shortTest a e cut ok x y = true := by
    simp only [shortCover,Bool.and_eq_true] at hr
    rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hr.1.1
    · exact hr.1.2
    · exact hr.2
  refine ⟨lin x y j k,?_,he,?_⟩
  · rcases he with he|he
    · rw [← he]; exact hz.1
    · have h := hz.1
      rw [he] at h
      exact neg_mem_iff.mp h
  simp only [shortTest,Bool.and_eq_true,decide_eq_true_eq] at ho
  have hq := (gram_sound ho.1.1.1).value ha he hval
  obtain ⟨hj',hk'⟩ := coords_le ho.1.1.2 ho.1.2 (hq.le.trans hm)
  have row := List.all_eq_true.mp ho.2 j (List.mem_range.mpr (Nat.lt_succ_of_le hj'))
  rw [Bool.or_eq_true] at row
  have rr := row.resolve_left (by simp [hj.ne'])
  have cell := List.all_eq_true.mp rr k (List.mem_range.mpr (Nat.lt_succ_of_le hk'))
  simpa [hq,not_lt.mpr hm,show j.gcd k = 1 from hp] using cell

end Erdos364.Long
