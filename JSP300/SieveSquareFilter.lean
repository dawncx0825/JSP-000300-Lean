import JSP300.SieveBatchFilter

namespace Erdos364.Sieve.Square

/-- Every candidate opposite factor is at most 2⁵⁶, below 2400⁵. -/
def Q : ℕ := 1040601409259347307201936192180013345347014657661481674909487127315775177503686880595638769067372563846598523942614636734666037394466736676767376766772139444337953182801020212046966620754733944587196386019851684172289789627555144798861708096993281159898282109788034252065451039548249911401392971342809618092235359486014133921255952208769369326059161391345853896057953327303951645891358009787224205830067606822995116270397694458349180567630356146159825702427322054544754752754643486383201441571621226189433643636788627570547402217021626496647400260019158925499454072818271438715426626884035250801465758628560172400953007098778663686277758908419723113336323466371153156574391356591854054281766436978319094161405317079333099385962088492365133502000941014098715125563854871855500551871219889003233247883877324310209562899035485814140712376812035246617104641761442462284922470358869360011682234793183229828225786244178097999620255401943164707395024489228228900406344989958533052173810516162207566524127683064434870800810263983510

set_option maxRecDepth 8000 in
theorem coverQ : cover Q 2400 = true := by decide +kernel

private lemma cover_pow {e : ℕ} (he : e≠0) : cover (Q^e) 2400 = true := by
  apply List.all_eq_true.mpr
  intro d hd
  apply decide_eq_true
  have h : d ≤ 1 ∨ 1 < d.gcd Q := of_decide_eq_true (List.all_eq_true.mp coverQ d hd)
  by_cases hz : d=0
  · left; omega
  refine h.imp_right (fun h' => ?_)
  have hh : d.gcd Q ∣ d.gcd (Q^e) := Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    (dvd_trans (Nat.gcd_dvd_right _ _) (dvd_pow_self _ he))
  exact h'.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hz)) hh)

private lemma gcd_square {m : ℕ} (h : Nat.Powerful m) : (m.gcd Q)^2 ∣ m := by
  have hq : Q ∣ Batch.P := by decide +kernel
  have hd : m.gcd Q ∣ m.gcd Batch.P := Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    (dvd_trans (Nat.gcd_dvd_right _ _) hq)
  exact dvd_trans (pow_dvd_pow_of_dvd hd 2) (Batch.gcd_square h)

def reject (m : ℕ) : Bool :=
  m % ((m.gcd Q)^2) != 0 || roughReject Q 2400 m || roughReject (Q^3) 2400 m ||
    roughReject (Q^9) 2400 m || roughReject (Q^27) 2400 m

theorem reject_sound (m : ℕ) (h : reject m = true) : ¬ Nat.Powerful m := by
  intro hp
  simp only [reject,Nat.mod_eq_zero_of_dvd (gcd_square hp),bne_self_eq_false,Bool.false_or,
    Bool.or_eq_true] at h
  rcases h with ((hg|hg)|hg)|hg
  · exact rough_sound coverQ hg hp
  · exact rough_sound (cover_pow (by decide : 3≠0)) hg hp
  · exact rough_sound (cover_pow (by decide : 9≠0)) hg hp
  · exact rough_sound (cover_pow (by decide : 27≠0)) hg hp

end Erdos364.Sieve.Square
