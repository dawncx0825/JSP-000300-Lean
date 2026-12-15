import JSP300.SieveBatchFilter

namespace Erdos364.Sieve.Batch
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

theorem duo : (scan reject 32447 && scan reject 32654) = true := by decide +kernel

theorem rows {b : ℕ} (hb : b = 32447 ∨ b = 32654)
    {A X : ℤ} (ha : 0 < A) : FineRow b A X := by
  rcases hb with rfl|rfl
  · exact certified (by decide) (Bool.and_eq_true _ _ |>.mp duo).1 ha
  · exact certified (by decide) (Bool.and_eq_true _ _ |>.mp duo).2 ha

end Erdos364.Sieve.Batch
