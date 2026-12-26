import Mathlib

namespace CZ

/-- At a sufficiently large scale, the cubic rate budget covers the quadratic overhead. -/
theorem choose_scale (η : ℝ) (hη : 0 < η) :
    ∃ n : ℕ, 1 ≤ n ∧ ((2 ^ (6 * n ^ 2) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (η * ((n ^ 3 : ℕ) : ℝ)) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (6 / η)
  have hn₀ : (0 : ℝ) < n := lt_trans (by positivity) hn
  have hscale : 6 ≤ η * n := ((div_lt_iff₀' hη).mp hn).le
  refine ⟨n, Nat.succ_le_of_lt (by exact_mod_cast hn₀), ?_⟩
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  calc
    6 * (n : ℝ) ^ 2 ≤ (η * n) * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hscale (sq_nonneg _)
    _ = η * (n : ℝ) ^ 3 := by ring

end CZ
