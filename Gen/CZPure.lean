import Gen.Diagonal

noncomputable section
namespace Gen

open Filter Topology

/-- Largest product of CZ output dimensions with an auxiliary index of size one. -/
def czBest (k : ℕ) : ℕ :=
  sSup {u : ℕ | ∃ m s : ℕ, 0 < m ∧ 0 < s ∧ CZ.feasible k 1 m s ∧ u = m*s}

theorem cz_specialize
    (pure_lim : ∀ (M : Fin 2 → Matrix (Fin 2) (Fin 2) ℚ), 0 < mass M →
      Tendsto (fun k : ℕ => Real.logb 2 (best M k) / k) atTop (𝓝 (Real.logb 2 (mass M)))) :
    Tendsto (fun k : ℕ => Real.logb 2 (czBest k) / k) atTop (𝓝 2) := by
  have hmass : mass (diag CZ.sign) = 4 := by
    have hne (x y : Fin 2) : CZ.sign x y ≠ 0 := by
      unfold CZ.sign
      split <;> norm_num
    rw [diag_mass]
    norm_num [Fintype.card_subtype, hne, Fintype.card_prod]
  have hbest : best (diag CZ.sign) = czBest := by
    funext k
    simp only [best, pairs, hit, diag_pow, diag_pure, czBest, CZ.feasible, CZ.cz]
  have hlim := pure_lim (diag CZ.sign) (by rw [hmass]; norm_num)
  rw [hbest, hmass, show (↑(4 : ℕ) : ℝ) = 2 ^ (2 : ℕ) by norm_num,
    Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlim
  exact hlim

end Gen
