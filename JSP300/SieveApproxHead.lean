import JSP300.SieveApproxUnit
import JSP300.SieveApproxStream

namespace Erdos364.Sieve.Approx.Band

def Head (K H T : ℕ) : Prop :=
  ∀ {a c d : ℕ}, 0 < a → 0 < c → d ≤ T → d^3*c^2=K*a^2+1 → d^3*c^2 ≤ H →
    ¬ Triple (K*a^2)

/-- Indices lo through lo+len−1 correspond to d = 1 + step*i. -/
def Block (K H step lo len : ℕ) : Prop :=
  ∀ {a c i : ℕ}, i < len → 0 < a → 0 < c →
    (1+step*lo+step*i)^3*c^2=K*a^2+1 → (1+step*lo+step*i)^3*c^2 ≤ H →
    ¬ Triple (K*a^2)

theorem of_stream {K H step lo len n w : ℕ} {skip : ℕ → Bool}
    (hs : 0 < step) (hp : skips K skip)
    (h : stream (Unit.failed K) K H step (step*(lo+len)) skip n (1+step*lo) 1 w = true) :
    Block K H step lo len := by
  intro a c i hi ha hc he hb
  have hh : 1+step*lo+step*i ≤ step*(lo+len) := by
    have h' := Nat.mul_lt_mul_of_pos_left hi hs
    rw [Nat.mul_add]
    omega
  exact Unit.failed_sound (stream_sound hp h hh (by decide) (fun _ => hc) ha hc he hb)

theorem join {K H step lo n m : ℕ}
    (h : Block K H step lo n) (g : Block K H step (lo+n) m) :
    Block K H step lo (n+m) := by
  intro a c i hi ha hc he hb
  rcases lt_or_ge i n with hx|hx
  · exact h hx ha hc he hb
  · have eq : 1+step*lo+step*i = 1+step*(lo+n)+step*(i-n) := by
      have hmul : step*n+step*(i-n) = step*i := by
        rw [← Nat.mul_add,show n+(i-n)=i by omega]
      rw [Nat.mul_add]
      omega
    rw [eq] at he hb
    exact g (i:=i-n) (by omega) ha hc he hb

private theorem residue {K step : ℕ}
    (h : K=8 ∧ step=8 ∨ K=27 ∧ step=12) {a c d : ℕ}
    (he : d^3*c^2=K*a^2+1) (ht : Triple (K*a^2)) :
    d%step=1 := by
  have hstep : step=8 ∨ step=12 := h.imp And.right And.right
  have hr : ∀ x y : Fin step, (x.val^3*y.val^2)%step=1 → x.val=1 := by
    rcases hstep with rfl|rfl <;> decide +kernel
  have hm : (d%step)^3*(c%step)^2%step=1 := by
    rw [Nat.mul_mod,← Nat.pow_mod,← Nat.pow_mod,← Nat.mul_mod,he]
    have := ht.four
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  exact hr ⟨d%step,Nat.mod_lt _ (by omega)⟩ ⟨c%step,Nat.mod_lt _ (by omega)⟩ hm

theorem head {K H step len : ℕ}
    (h : K=8 ∧ step=8 ∨ K=27 ∧ step=12) (g : Block K H step 0 len) :
    Head K H (step*len) := by
  intro a c d ha hc hd he hb ht
  have hm := residue h he ht
  have eq : d = 1+step*0+step*(d/step) := by
    simpa only [hm,mul_zero,add_zero] using (Nat.mod_add_div d step).symm
  have hi : d/step < len := by
    by_contra! hn
    have hle := Nat.mul_le_mul_left step hn
    omega
  rw [eq] at he hb
  exact g hi ha hc he hb ht

theorem first2 : Block 8 ((2^109-1)/8+1) 8 0 1 := by
  intro a c i hi ha hc he hb
  obtain rfl : i=0 := by omega
  simp only [mul_zero,add_zero,one_pow,one_mul] at he hb
  exact Unit.dOne2 ha he hb

theorem first3 : Block 27 ((2^98-1)/27+1) 12 0 1 := by
  intro a c i hi ha hc he hb
  obtain rfl : i=0 := by omega
  simp only [mul_zero,add_zero,one_pow,one_mul] at he hb
  exact Unit.dOne3 ha he hb

end Erdos364.Sieve.Approx.Band
