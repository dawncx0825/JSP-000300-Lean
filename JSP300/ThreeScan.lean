import JSP300.ThreeTail
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Erdos364.Three
variable {α : Type} {b T H i n m : ℕ} {g : Gate b} {step : Step b α} {w w' : α}

lemma feed_sound {f : ℕ → α → Option α} (h : feed f i n w = some w')
    {j : ℕ} (hj : i ≤ j) (hj' : j < i+n) : ∃ a a', f j a = some a' := by
  induction n generalizing i w with
  | zero => omega
  | succ n ih =>
    rw [feed] at h
    cases he : f i w with
    | none => simp [he] at h
    | some u =>
      rcases hj.eq_or_lt with rfl|hl
      · exact ⟨w,u,he⟩
      · exact ih (i:=i+1) (w:=u) (by simpa [he] using h) hl (by omega)

/-- Batches can have unrelated initial and final states. Each individual
certificate is existentially recovered before the batches are joined. -/
def Certified {b : ℕ} {α : Type} (T H : ℕ) (g : Gate b) (step : Step b α) (i n : ℕ) :=
  ∀ x y : ℕ, 1 ≤ x → x^2+b*y^2 ≤ cap T H → i ≤ y → y < i+n →
    ∃ a a', cell T g step y x a = some a'

theorem certified (h : stream T H g step i n w = some w') : Certified T H g step i n := by
  intro x y hx hc hy hy'
  obtain ⟨a,a',ha⟩ := feed_sound (f:=line T H g step) h hy hy'
  refine feed_sound (f:=cell T g step y) ha hx ?_
  have hm : x ≤ Nat.sqrt (cap T H - b*y^2) := Nat.le_sqrt'.mpr (by omega)
  omega

theorem Covered.certified (h : Covered T H g step i n) : Certified T H g step i n := by
  obtain ⟨a,a',ha⟩ := h
  exact Three.certified ha

theorem Certified.join (h : Certified T H g step i n) (k : Certified T H g step (i+n) m) :
    Certified T H g step i (n+m) := by
  intro x y hx hc hy hy'
  rcases lt_or_ge y (i+n) with hl|hl
  · exact h x y hx hc hy hl
  · exact k x y hx hc hl (by omega)

theorem tail (hb : 0 < b) (sound : StepSound T H g step)
    (checked : Certified T H g step 1 (rows b T H)) : Tail b T H g := by
  intro c d t s hc hd he hx hy hz htp hsp hnt hns hr hcb hg
  let x := t.re.natAbs
  let y := t.im.natAbs
  have hx' : 1 ≤ x := by unfold x; omega
  have hy' : 1 ≤ y := by unfold y; omega
  have heq : (⟨x,y⟩ : Vec b) = t := by
    ext <;> simp [x,y,abs_of_pos hx,abs_of_pos hy]
  have hnorm : x^2+b*y^2 = c := by
    rw [← heq,Zsqrtd.norm_def] at hnt
    change (x:ℤ)*x - -(b:ℤ)*y*y = c at hnt
    have h1 : (x:ℤ)^2+b*(y:ℤ)^2 = c := by linear_combination hnt
    exact_mod_cast h1
  have hcap : c ≤ cap T H := by
    rw [cap,Nat.le_sqrt',Nat.le_div_iff_mul_le (by positivity)]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd 3)).trans he
  have hrow : y ≤ rows b T H := by
    rw [rows,Nat.le_sqrt',Nat.le_div_iff_mul_le hb,mul_comm]
    omega
  obtain ⟨a,a',ha⟩ := checked x y hx' (hnorm.le.trans hcap) hy' (by omega)
  have hgcd : x.gcd y = 1 := htp
  simp only [cell,hnorm,heq,hg,hcb.gcd_eq_one,hgcd,beq_self_eq_true,
    Bool.and_self,ite_true] at ha
  exact sound hc hd he hx hy hz htp hsp hnt hns hr hcb hg ha

end Erdos364.Three
