import CZ.Defs
import CZ.Cards
import CZ.Cost
import CZ.Budget
import CZ.Logs

namespace CZ

/-- The finite construction attains rate two at every positive overhead allowance. -/
theorem lower_rate
    (finite : ∀ n : ℕ, feasible (n^3) (budget n) (2^(n^3)) (2^(n^3)))
    (η : ℝ) (hη : 0 < η) : (2 : ℝ) ∈ rates η := by
  obtain ⟨n, hn, hscale⟩ := choose_scale η hη
  have hk : 0 < n^3 := Nat.pow_pos hn
  have hJ : 0 < budget n := by unfold budget; positivity
  have hm : 0 < 2^(n^3) := by positivity
  refine ⟨n^3, budget n, 2^(n^3), 2^(n^3), hk, hJ, hm, hm, ?_, finite n, (log_exact hk).symm⟩
  exact (Nat.cast_le.mpr (cost_bound n hn)).trans hscale

end CZ
