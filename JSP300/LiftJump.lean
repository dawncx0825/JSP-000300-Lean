import JSP300.LiftBudget

namespace Erdos364.Lift

/-- Two possible offsets, each encoded by five bits, for each residue modulo 18. -/
def off (table x : ℕ) := (table >>> (5*(x%18))) % 32

def choose (b c : ℕ) : Bool :=
  c%2 != 0 &&
    if b%3 == 0 then c%9 == 1 || c%9 == 8
    else if b%3 == 1 then c%9 == 4 || c%9 == 5
    else c%9 == 3 || c%9 == 6

def gate (b k u v : ℕ) : Bool :=
  18%k == 0 && (List.range 18).all fun x =>
    (List.range 18).all fun j =>
      !choose b (x+b*j) || j%k == off u x || j%k == off v x

theorem uncovered {b c k u v : ℕ} (hg : gate b k u v = true)
    (ho : c%2 ≠ 0) (hp : preferred b c) :
    (c/b)%k = off u (c%b) ∨ (c/b)%k = off v (c%b) := by
  simp only [gate,Bool.and_eq_true,beq_iff_eq] at hg
  let x := c%b
  let j := c/b
  have hk : k ∣ 18 := Nat.dvd_of_mod_eq_zero hg.1
  have h0 := List.all_eq_true.mp hg.2 (x%18)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have h := List.all_eq_true.mp h0 (j%18)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have he : (x%18+b*(j%18))%18=c%18 := by
    rw [Nat.add_mod,Nat.mod_mod,Nat.mul_mod b,Nat.mod_mod,← Nat.mul_mod,← Nat.add_mod]
    rw [show x+b*j=c from Nat.mod_add_div _ _]
  have h2 : (x%18+b*(j%18))%2=c%2 := by omega
  have h9 : (x%18+b*(j%18))%9=c%9 := by omega
  have hgood : choose b (x%18+b*(j%18)) = true := by
    unfold preferred at hp
    simp only [choose,h2,h9,Bool.and_eq_true,beq_iff_eq,bne_iff_ne]
    exact ⟨ho,by split_ifs at hp ⊢ <;> simpa only [Bool.or_eq_true,beq_iff_eq] using hp⟩
  simpa only [hgood,Bool.not_true,Bool.false_or,Bool.or_eq_true,beq_iff_eq,
    Nat.mod_mod_of_dvd j hk,off,Nat.mod_mod] using h

theorem progression {b c k x y : ℕ} (hx : x = c%b) (hy : (c/b)%k = y) :
    c = x+b*y+(b*k)*(c/b/k) := by
  rw [hx,← hy,add_assoc,mul_assoc,← mul_add,Nat.mod_add_div,Nat.mod_add_div]

end Erdos364.Lift
