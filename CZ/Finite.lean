import CZ.Batch
import CZ.Finish
import CZ.Flatten
import CZ.Repeat
import CZ.Transport

namespace CZ

/-- The entire finite restriction, including all fresh interpolation indices.
    No relation between input and output labels is assumed in the conclusion. -/
theorem finite_extraction (n : ℕ) :
    feasible (n^3) (budget n) (2^(n^3)) (2^(n^3)) := by
  obtain ⟨ex, ey, hc⟩ := flatten_block n
  obtain ⟨hj, hp, hq⟩ := cards n
  have h := finish_step (step_repeat (batch n) n)
  unfold feasible
  refine extract_equiv h ex ey (Fintype.equivOfCardEq ?_)
    (Fintype.equivOfCardEq ?_) (Fintype.equivOfCardEq ?_) hc
  · exact (Fintype.card_fin _).trans hj.symm
  · exact (Fintype.card_fin _).trans hp.symm
  · exact (Fintype.card_fin _).trans hq.symm

end CZ
