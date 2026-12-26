import CZ.Defs

namespace CZ

def signK (κ : ℚ) (x y : Fin 2) : ℚ := if x = 0 ∧ y = 0 then κ else 1

def ratesK (κ : ℚ) (η : ℝ) : Set ℝ :=
  {r | ∃ k J m s : ℕ, 0 < k ∧ 0 < J ∧ 0 < m ∧ 0 < s ∧
    (J : ℝ) ≤ (2 : ℝ) ^ (η * k) ∧
    Extract (power (signK κ) k) (Fin J) (Fin m) (Fin s) ∧
    r = Real.logb 2 (↑(m*s : ℕ)) / k}

theorem rates_neg : ratesK (-1) = rates := rfl

noncomputable def r (κ : ℚ) : ℝ :=
  limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (fun η => sSup (ratesK κ η))

theorem parameter_result
    (h : Filter.Tendsto (fun η => sSup (rates η)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 2)) :
    r (-1) = 2 := by
  rw [r, rates_neg]
  exact h.limUnder_eq

end CZ
