import JSP300.SieveApproxHead
import JSP300.Sieve14Tight

namespace Erdos364.Sieve.Approx.Band

theorem initial {K H step len m n w : ℕ} {skip : ℕ → Bool}
    (hs : 0 < step) (hp : skips K skip) (hm : 0 < m) (hu : (m-1)^2 ≤ K)
    (h : stream (Unit.failed K) K H step (step*len) skip n 1 m w = true) :
    Block K H step 0 len := by
  intro a c i hi ha hc he hb
  simp only [mul_zero,add_zero] at he hb
  have hh : 1+step*i ≤ step*len := by
    have h' := Nat.mul_lt_mul_of_pos_left hi hs
    omega
  have hmin : i=0 → m ≤ c := by
    rintro rfl
    simp only [mul_zero,add_zero,one_pow,one_mul] at he
    by_contra! hbad
    have hle := (Nat.pow_le_pow_left (show c ≤ m-1 by omega) 2).trans hu
    have hge := Nat.le_mul_of_pos_right K (pow_pos ha 2)
    omega
  exact Unit.failed_sound (stream_sound hp h hh hm hmin ha hc he hb)

def GenericHead (b T : ℕ) : Prop :=
  ∀ {n a c d : ℕ}, Triple n → Rep n a b → Rep (n+1) c d →
    n+1 ≤ Mid.limit b → d ≤ T → False

theorem general {b step len : ℕ} (hs : step=4 ∨ step=8 ∨ step=12 ∨ step=24)
    (hdiv : ∀ n : ℕ, 4 ∣ n → b^3 ∣ n → step ∣ n)
    (g : Block (b^3) (Mid.limit b) step 0 len) : GenericHead b (step*len) := by
  intro n a c d ht f r hb hd
  have hk : n = b^3*a^2 := f.eq.trans (Nat.mul_comm _ _)
  have hdv := hdiv n ht.four (by rw [hk]; exact dvd_mul_right _ _)
  have he : d^3*c^2 = n+1 := (Nat.mul_comm _ _).trans r.eq.symm
  have hf : ∀ x y : Fin step, (x.val^3*y.val^2)%step=1 → x.val=1 := by
    rcases hs with rfl|rfl|rfl|rfl <;> decide +kernel
  have hm : (d%step)^3*(c%step)^2%step=1 := by
    rw [Nat.mul_mod,← Nat.pow_mod,← Nat.pow_mod,← Nat.mul_mod,he,Nat.add_mod,
      Nat.mod_eq_zero_of_dvd hdv,zero_add,Nat.mod_mod,Nat.mod_eq_of_lt (by omega)]
  have hr := hf ⟨d%step,Nat.mod_lt _ (by omega)⟩ ⟨c%step,Nat.mod_lt _ (by omega)⟩ hm
  change d%step=1 at hr
  have eq : d = 1+step*0+step*(d/step) := by
    simpa only [hr,mul_zero,add_zero] using (Nat.mod_add_div d step).symm
  have hi : d/step < len := by
    by_contra! hn
    have hle := Nat.mul_le_mul_left step hn
    omega
  have hu : d^3*c^2 ≤ Mid.limit b := he.le.trans hb
  rw [eq,hk] at he
  rw [eq] at hu
  exact g hi f.apos r.apos he hu (hk ▸ ht)

#print axioms general
end Erdos364.Sieve.Approx.Band
