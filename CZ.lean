import CZ.Dense
import CZ.Finite
import CZ.Limit
import CZ.LowerRate
import CZ.Parameter
import CZ.UpperRate

open Filter Topology
namespace CZ

/-- The right-hand limit in the definition exists and equals two. -/
theorem rate_tendsto :
    Tendsto (fun η => sSup (ratesK (-1) η)) (𝓝[>] 0) (𝓝 2) := by
  rw [rates_neg]
  exact rate_limit rates (lower_rate finite_extraction) upper_rate

/-- Exact four-leg extraction rate for κ = -1 (Eto, §7.6). -/
theorem r_neg_one : r (-1) = 2 :=
  parameter_result rate_tendsto

/-- The same limit with all eight input indices summed independently, before
    collapsing the equality indicators in the source tensor. -/
theorem dense_rate_tendsto :
    Tendsto (fun η : ℝ => sSup {a : ℝ | ∃ k J m s : ℕ,
      0 < k ∧ 0 < J ∧ 0 < m ∧ 0 < s ∧ (J : ℝ) ≤ (2 : ℝ) ^ (η * k) ∧
      DenseRestriction (power (signK (-1)) k) (Fin J) (Fin m) (Fin s) ∧
      a = Real.logb 2 (↑(m*s : ℕ)) / k}) (𝓝[>] 0) (𝓝 2) := by
  simpa only [ratesK, extract_iff_dense] using rate_tendsto

end CZ
