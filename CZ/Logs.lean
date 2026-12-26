import Mathlib

namespace CZ

theorem log_upper {k m s J : ℕ} (hk : 0 < k) (hm : 0 < m) (hs : 0 < s)
    {η : ℝ} (hJ : (J : ℝ) ≤ (2 : ℝ) ^ (η * k)) (hb : m * s ≤ J * 2^k * 2^k) :
    Real.logb 2 (↑(m * s : ℕ)) / k ≤ 2 + η := by
  have htwo : (1 : ℝ) < 2 := by norm_num
  have hms : (0 : ℝ) < ↑(m * s : ℕ) := by positivity
  apply (div_le_iff₀ (show (0 : ℝ) < k by exact_mod_cast hk)).2
  rw [Real.logb_le_iff_le_rpow htwo hms]
  calc
    (↑(m * s : ℕ) : ℝ) ≤ (J : ℝ) * 2^k * 2^k := by exact_mod_cast hb
    _ ≤ (2 : ℝ) ^ (η * k) * 2^k * 2^k := by gcongr
    _ = (2 : ℝ) ^ ((2 + η) * k) := by
      rw [show (2 + η) * (k : ℝ) = η * k + k + k by ring,
        Real.rpow_add (zero_lt_one.trans htwo), Real.rpow_add (zero_lt_one.trans htwo),
        Real.rpow_natCast]

theorem log_exact {k : ℕ} (hk : 0 < k) :
    Real.logb 2 (↑(2^k * 2^k : ℕ)) / k = 2 := by
  apply (div_eq_iff (show (k : ℝ) ≠ 0 by positivity)).2
  rw [← pow_add, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), Nat.cast_add, mul_one, two_mul]

end CZ
