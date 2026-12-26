import Mathlib

namespace CZ

/-- The two overhead factors have product at most `2 ^ (6 * n ^ 2)`. -/
theorem cost_bound (n : ℕ) (hn : 1 ≤ n) :
    ((2 ^ n) ^ n * (2 ^ n * (n * (2 ^ n) ^ 2 + 1)) ^ n : ℕ) ≤ 2 ^ (6 * n ^ 2) := by
  have h : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have hsq : 1 ≤ (2 ^ n) ^ 2 := Nat.pow_pos (Nat.le_trans hn (Nat.le_of_lt h))
  have inner : n * (2 ^ n) ^ 2 + 1 ≤ 2 ^ n * (2 ^ n) ^ 2 := by
    calc
      _ ≤ n * (2 ^ n) ^ 2 + (2 ^ n) ^ 2 := Nat.add_le_add_left hsq _
      _ = (n + 1) * (2 ^ n) ^ 2 := (Nat.succ_mul _ _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ h
  calc
    _ ≤ (2 ^ n) ^ n * (2 ^ n * (2 ^ n * (2 ^ n) ^ 2)) ^ n :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ inner) n)
    _ = 2 ^ (5 * n ^ 2) := by
      simp only [← Nat.pow_mul, ← Nat.pow_add]
      apply congrArg (fun k : ℕ => 2 ^ k)
      simp only [Nat.pow_two, Nat.mul_two, Nat.add_mul]
      omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by decide : 5 ≤ 6))

end CZ
