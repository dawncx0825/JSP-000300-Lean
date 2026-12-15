import JSP300.SieveGrid
import Mathlib.Tactic.IntervalCases

namespace Erdos364.Sieve
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

private theorem runs0 (i : ℕ) (hi : i < 24) :
    grid ⟨65536,73728,108,192,54⟩ i = true := by
  interval_cases i <;> decide +kernel

private theorem runs1 (i : ℕ) (hi : i < 16) :
    grid ⟨73728,82944,81,128,36⟩ i = true := by
  interval_cases i <;> decide +kernel

private theorem runs2 (i : ℕ) (hi : i < 12) :
    grid ⟨82944,98304,54,96,27⟩ i = true := by
  interval_cases i <;> decide +kernel

private theorem runs3 (i : ℕ) (hi : i < 7) :
    grid ⟨98304,110592,32,54,16⟩ i = true := by
  interval_cases i <;> decide +kernel

private theorem runs4 (i : ℕ) (hi : i < 5) :
    grid ⟨110592,124416,24,36,12⟩ i = true := by
  interval_cases i <;> decide +kernel

private theorem runs5 (i : ℕ) (hi : i < 3) :
    grid ⟨124416,131072,16,24,8⟩ i = true := by
  interval_cases i <;> decide +kernel

theorem grids_ok {w : Band} (hw : w ∈ bands) :
    ∀ i, i < (w.odd+7)/8 → grid w i = true := by
  simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl
  · exact runs0
  · exact runs1
  · exact runs2
  · exact runs3
  · exact runs4
  · exact runs5

end Erdos364.Sieve
