import JSP300.SieveSquareTail
import JSP300.SieveSquareGrid

namespace Erdos364.Sieve.Square

/- Joining certificates checks both the endpoints and the order of every part. -/

def Bundle (start stop : ℕ) (rs : List Row) : Prop :=
  start+8*rs.length=stop ∧ walk start rs=true

theorem bundle_join {i j k : ℕ} {rs ss : List Row} (h : Bundle i j rs) (g : Bundle j k ss) :
    Bundle i k (rs++ss) := by
  induction rs generalizing i with
  | nil =>
    have hij : i=j := by simpa using h.1
    subst j
    simpa using g
  | cons r rs ih =>
    have hl := h.1
    simp only [List.length_cons] at hl
    have hh := h.2
    simp only [walk,Bool.and_eq_true] at hh
    have hrec := ih (i:=i+8) ⟨by omega,hh.2⟩
    have hlen := hrec.1
    refine ⟨by simp only [List.cons_append,List.length_cons]; omega,?_⟩
    simp only [List.cons_append,walk,Bool.and_eq_true]
    exact ⟨hh.1,hrec.2⟩

def cross (rs ss : List Row) : Bool := rs.all fun r => ss.all (rowCheck r)

theorem cross_left {rs ss ts : List Row} (h : cross rs ts=true) (g : cross ss ts=true) :
    cross (rs++ss) ts=true := by
  simpa only [cross,List.all_append,Bool.and_eq_true] using And.intro h g

theorem cross_right {rs ss ts : List Row} (h : cross rs ss=true) (g : cross rs ts=true) :
    cross rs (ss++ts)=true := by
  apply List.all_eq_true.mpr
  intro r hr
  rw [List.all_append,Bool.and_eq_true]
  exact ⟨List.all_eq_true.mp h r hr,List.all_eq_true.mp g r hr⟩

theorem block_join {T base : ℕ} {rs ss : List Row}
    (h : Bundle base (base+T) rs) (g : Bundle ((base+2)%8) ((base+2)%8+T) ss)
    (hc : cross rs ss=true) : blocks T base rs ss=true := by
  have he := h.1
  have hf := g.1
  simp only [blocks,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨⟨by omega,by omega⟩,h.2⟩,g.2⟩,hc⟩

/-- The starting point for Newton iteration is a suggestion only. -/
def firstGuess (n : ℕ) : ℕ :=
  if n < 2^36 then 4096 else if n < 2^39 then 8192 else if n < 2^42 then 16384
  else if n < 2^45 then 32768 else if n < 2^48 then 65536 else if n < 2^51 then 131072
  else if n < 2^54 then 262144 else 524288

def spanLen (n x : ℕ) : ℕ :=
  if n < x^3 then 0 else
    let r := Nat.nthRoot.go 1 n 8 (firstGuess n)
    if r^3 ≤ n ∧ n < (r+1)^3 then (r+36-x)/36 else (Nat.nthRoot 3 n+36-x)/36

theorem spanLen_eq (n x : ℕ) : spanLen n x = (Nat.nthRoot 3 n+36-x)/36 := by
  unfold spanLen
  split
  · rename_i h
    have hh := (Nat.nthRoot_lt_iff (by decide : 3≠0)).mpr h
    omega
  dsimp only
  split
  · rename_i h
    have h1 := (Nat.le_nthRoot_iff (by decide : 3≠0)).mpr h.1
    have h2 := (Nat.nthRoot_lt_iff (by decide : 3≠0)).mpr h.2
    omega
  · rfl

def entry (reject : ℕ → Bool) (T : ℕ) (left : Bool) (u i : ℕ) : Bool :=
  let x := T+1+i
  let a := root left (u^2*x^3)
  if select x a then
    let L := cap a - (if left then 2 else 0)
    (List.range (spanLen (L/u^2) x)).all fun j =>
      let q := root left (u^2*(x+36*j)^3)
      reject (alt left q) || badRight q
  else true

def lane (reject : ℕ → Bool) (T r : ℕ) : Bool :=
  entry reject T (decide (r%72<36)) (2*(r/72)+1) (r%36)

def lot (reject : ℕ → Bool) (T lo hi : ℕ) : Bool :=
  (List.range (hi-lo)).all fun j => lane reject T (lo+j)

theorem lot_iff {reject : ℕ → Bool} {T lo hi : ℕ} :
    lot reject T lo hi=true ↔ ∀ r, lo ≤ r → r < hi → lane reject T r=true := by
  constructor
  · intro h r hl hh
    have hr := List.all_eq_true.mp h (r-lo) (List.mem_range.mpr (by omega))
    rwa [Nat.add_sub_of_le hl] at hr
  · intro h
    apply List.all_eq_true.mpr
    intro j hj
    have := List.mem_range.mp hj
    exact h _ (by omega) (by omega)

theorem lot_join {reject : ℕ → Bool} {T i j k : ℕ} (h : lot reject T i j=true)
    (g : lot reject T j k=true) : lot reject T i k=true := by
  apply lot_iff.mpr
  intro r hr hs
  rcases lt_or_ge r j with a|a
  · exact lot_iff.mp h _ hr a
  · exact lot_iff.mp g _ a hs

def endLane (T : ℕ) := 72*((upper T+1)/2)

theorem tail_of_lot {reject : ℕ → Bool} (safe : ∀ m, reject m=true → ¬ Nat.Powerful m)
    {T hi : ℕ} (hhi : hi=endLane T) (ok : lot reject T 0 hi=true) : Tail T := by
  have hv := lot_iff.mp ok
  unfold endLane at hhi
  apply tail_of_both safe
  intro i hi'
  rw [both,Bool.and_eq_true]
  constructor
  · apply List.all_eq_true.mpr
    intro j hj
    have := List.mem_range.mp hj
    have h := hv (72*i+j) (by omega) (by omega)
    rw [lane,show (72*i+j)%72=j by omega,show (72*i+j)/72=i by omega,
      show (72*i+j)%36=j by omega,decide_eq_true this] at h
    simp only [entry,spanLen_eq] at h
    exact h
  · apply List.all_eq_true.mpr
    intro j hj
    have := List.mem_range.mp hj
    have h := hv (72*i+36+j) (by omega) (by omega)
    rw [lane,show (72*i+36+j)%72=36+j by omega,show (72*i+36+j)/72=i by omega,
      show (72*i+36+j)%36=j by omega,decide_eq_false (by omega : ¬36+j<36)] at h
    simp only [entry,spanLen_eq] at h
    exact h

end Erdos364.Sieve.Square
