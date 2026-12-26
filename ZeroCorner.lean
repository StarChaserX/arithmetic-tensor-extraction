import Gen

/-! A missing entry changes the optimal rate. The parameter zero uses the
same feasible sets as the nonzero family, extended to the zero corner. -/

open Filter Topology
namespace Gen

theorem zero_mass : mass (diag (CZ.signK 0)) = 3 := by
  rw [diag_mass, Fintype.card_subtype]
  decide +kernel

theorem zero_limit :
    Tendsto (fun η => sSup (CZ.ratesK 0 η)) (𝓝[>] 0) (𝓝 (Real.logb 2 3)) := by
  have hp : 0 < mass (diag (CZ.signK 0)) := by rw [zero_mass]; decide
  have h := assisted_of_achieve hp (achieve _ hp)
  rw [param_rates, zero_mass] at h
  simpa using h

theorem zero_rate : CZ.r 0 = Real.logb 2 3 := zero_limit.limUnder_eq

theorem zero_pure_limit :
    Tendsto (fun k : ℕ => Real.logb 2 (best (diag (CZ.signK 0)) k) / k)
      atTop (𝓝 (Real.logb 2 3)) := by
  have hp : 0 < mass (diag (CZ.signK 0)) := by rw [zero_mass]; decide
  have h := pure_limit_of_achieve hp (achieve _ hp)
  rw [zero_mass] at h
  simpa using h

theorem all_parameters (κ : ℚ) :
    CZ.r κ = if κ = 0 then Real.logb 2 3 else 2 := by
  by_cases h : κ = 0
  · subst κ
    simpa using zero_rate
  · simpa [h] using family_rate κ h

end Gen
