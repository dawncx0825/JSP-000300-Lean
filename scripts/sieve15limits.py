"""Emit the logarithmic comparison leaves for each next interval."""
from pathlib import Path
from sieve15 import bands
def exp(a):
    i=j=0
    while a%2==0:a//=2;i+=1
    while a%3==0:a//=3;j+=1
    assert a==1
    return f'(i:={i}) (j:={j})'
s="""import JSP300.Sieve15Base
import JSP300.SieveTight

namespace Erdos364.Sieve.Low
open Real Score
noncomputable section
set_option maxHeartbeats 1200000

theorem slices_cover {b : ℕ} (hl : 32768 ≤ b) (hu : b < 65536) :
    ∃ w ∈ slices, w.lo ≤ b ∧ b < w.hi := by
  simp [slices]
  omega

private lemma logcut {x m i j : ℕ} (h : m ≤ x) (he : m=2^i*3^j) :
    (i:ℝ)*log 2 + (j:ℝ)*log 3 ≤ log x := by
  rw [he] at h
  have h1 := log_le_log (by positivity : (0:ℝ)<2^i*3^j) (by exact_mod_cast h : (2:ℝ)^i*3^j ≤ x)
  rwa [log_mul (by positivity) (by positivity),log_pow,log_pow] at h1

private def Pass (w : Slice) : Prop :=
  ∀ a b : ℕ, w.lo ≤ b → ∀ r s : ℝ,
    0.34258*log a + 1.04577*log b ≤ 10.607 + r*log 2 + s*log 3 →
    ((s = 2.021 → (r = 0.54 → a < w.two) ∧ (r = 0.76 → a < w.odd) ∧
      (r = 0.16 → a < w.rest)) ∧ (s = 0.91 → r ≤ 0.76 → a < w.active))

private theorem pass_all {w : Slice} (hw : w ∈ slices) : Pass w := by
  have l2 := log_two_gt_d9
  have u2 := log_two_lt_d9
  have l3 := log_three_gt_d9
  have u3 := log_three_lt_d9
  simp only [slices,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl
"""
for lo,hi,two,odd,other,act in bands:
    s+='  · intro a b hb r s h\n'
    s+=f'    have hlog := logcut hb {exp(lo)} (by decide)\n'
    s+='    constructor\n    · intro hs; subst s\n'
    s+='      refine ⟨?_,?_,?_⟩ <;> intro he <;> subst r <;> by_contra! ha\n'
    for top in (two,odd,other):
        s+=f'      · have := logcut ha {exp(top)} (by decide)\n        norm_num at this hlog\n        linarith\n'
    s+='    · intro hs hr; subst s\n      by_contra! ha\n'
    s+=f'      have := logcut ha {exp(act)} (by decide)\n      norm_num at this hlog\n'
    s+='      linarith [mul_le_mul_of_nonneg_right hr (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]\n'
base=Path('JSP300/SieveBands.lean').read_text()
s+='\n'+base[base.index('theorem band_valid'):base.index('  by_cases h3 : 3 ∣ n')].replace('65536','32768').replace('Band','Slice').replace('bands','slices').replace('(i:=16)','(i:=15)')
s+="""
  obtain ⟨hin,hact⟩ := pass_all hw a b hl _ _ H
  by_cases h3 : 3 ∣ n
  · left
    have h3p := Nat.prime_three.factorization_pos_of_dvd
      (Nat.zero_lt_one.trans h.big).ne' h3
    refine ⟨Nat.mod_eq_zero_of_dvd (hd.mp h3),hact (by simp [fee3,h3p.ne']) ?_⟩
    unfold fee2; split_ifs <;> norm_num
  right
  refine ⟨fun he => h3 (hd.mpr (Nat.dvd_of_mod_eq_zero he)),mod_nine h f h3,?_⟩
  have h3f : fee3 (n.factorization 3) = 2.021 :=
    by simp [fee3,Nat.factorization_eq_zero_of_not_dvd h3]
  obtain ⟨h2,ho,hr⟩ := hin h3f
"""
s+=base[base.index('  have h23 :'):base.index('end Erdos364.Sieve')].replace('bands','slices')
s+='end\nend Erdos364.Sieve.Low\n'
Path('JSP300/Sieve15Limits.lean').write_text(s)
