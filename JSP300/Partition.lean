import JSP300.CubicBridge
import JSP300.Sieve14Tight

namespace Erdos364.Finite
open Sieve

/-- Head and tail share the same inclusive bound on the successor. -/
def Head (b T : ℕ) : Prop :=
  ∀ {n a c d : ℕ}, Triple n → Rep n a b → Rep (n+1) c d →
    n+1 ≤ Mid.limit b → d ≤ T → False

def Exclude (b : ℕ) : Prop :=
  ∀ {n a : ℕ}, Triple n → Rep n a b → n+1 ≤ Mid.limit b → False

def Block (l u : ℕ) : Prop := ∀ b, l ≤ b → b < u → Exclude b

theorem pair {b T : ℕ} (head : Head b T) (tail : Lift.Tail b T (Mid.limit b)) : Exclude b := by
  intro n a h f hl
  obtain ⟨c,d,g⟩ := decompose (by omega : 0 < n+1) h.right
  rcases le_or_gt d T with hle|hgt
  · exact head h f g hl hle
  exact tail h f g hl hgt

theorem squareFactor {b p : ℕ} (hp : 1 < p) (hd : p^2 ∣ b) : Exclude b := by
  intro n a _ f _
  have h := f.sf p (by simpa only [sq] using hd)
  exact hp.ne' (Nat.isUnit_iff.mp h)

theorem join {l m u : ℕ} (left : Block l m) (right : Block m u) : Block l u := by
  intro b hlo hhi
  rcases lt_or_ge b m with h|h
  · exact left b hlo h
  exact right b h hhi

theorem one {b : ℕ} (h : Exclude b) : Block b (b+1) := by
  intro j hl hu
  rwa [show j=b by omega]

end Erdos364.Finite
