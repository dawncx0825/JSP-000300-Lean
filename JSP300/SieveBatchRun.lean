import JSP300.SieveBatchFilter

namespace Erdos364.Sieve.Batch
set_option maxHeartbeats 30000000
set_option maxRecDepth 12000

theorem endBlock : ((List.range 32).all fun i => scan reject (32736+i)) = true := by
  decide +kernel

theorem endRows {b : ℕ} (hl : 32736 ≤ b) (hh : b < 32768)
    {A X : ℤ} (ha : 0 < A) : FineRow b A X := by
  have h := List.all_eq_true.mp endBlock (b-32736) (List.mem_range.mpr (by omega))
  simp only [Nat.add_sub_of_le hl] at h
  exact certified (by omega) h ha

theorem restore (rest : FineCensus 32736) : FineCensus (2^15) := by
  intro A X C b ha hA hx hX hC hd hb hu hs hp
  rcases lt_or_ge b 32736 with h|h
  · exact rest A X C b ha hA hx hX hC hd hb h hs hp
  · exact endRows h hu ha

end Erdos364.Sieve.Batch
