import JSP300.SieveSquare

namespace Erdos364.Sieve.Square

def small (top : ℕ) : Bool :=
  (List.range (top/2)).all fun i =>
    let v := 2*i+1
    (List.range (top/8)).all fun j =>
      let z := 8*j+(v+2)%8
      check v z

theorem small_sound {top : ℕ} (h8 : 8 ∣ top) (ok : small top = true) : Head top := by
  intro a u v w z h hv hz
  have ho := h.odd
  have hi : v/2 < top/2 := by omega
  have hj : z/8 < top/8 := by omega
  have h1 := List.all_eq_true.mp ok (v/2) (List.mem_range.mpr hi)
  have h2 := List.all_eq_true.mp h1 (z/8) (List.mem_range.mpr hj)
  have h3 := h.mod_eight
  have he : 2*(v/2)+1=v := by omega
  have hf : 8*(z/8)+(v+2)%8=z := by omega
  simp only [he,hf] at h2
  exact check_sound h h2

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 10000 in
theorem small64 : small 64 = true := by decide +kernel

theorem head64 : Head 64 := small_sound (by decide) small64
#print axioms head64

end Erdos364.Sieve.Square
