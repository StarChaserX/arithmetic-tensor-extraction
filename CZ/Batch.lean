import CZ.Block
import CZ.Cards
import CZ.Interpolate
import CZ.Parallel
import CZ.Single
import CZ.StepReindex

namespace CZ

/-- The parallel copies share one interpolation index for their total degree. -/
theorem batch (n : ℕ) :
    Step (power (block n) n) (Labels n) (Fresh n) (Labels n) (Labels n) := by
  have h := raw_parallel (raw_single (block n) (block_ne n)) n
  exact step_aux (interpolate h) (Classical.choice (aux_equiv n))

end CZ
