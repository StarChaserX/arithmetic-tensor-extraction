import Mathlib

namespace CZ

theorem square_exp (x v w g : ℕ) (h : x + w = v + g) (z : ℚ) (hz : z ≠ 0) :
    z ^ (2*x*v) * (z ^ (x*x + 2*x*w))⁻¹ * z ^ (g*g) = z ^ (Nat.dist g x ^ 2) := by
  have he : 2*x*v + g*g = Nat.dist g x ^ 2 + (x*x + 2*x*w) := by
    have hmul := congrArg (fun t : ℕ => 2*x*t) h
    generalize hd : Nat.dist g x = d
    have hcases : g = x + d ∨ x = g + d := by
      unfold Nat.dist at hd
      omega
    clear hd
    rcases hcases with rfl | rfl <;> linarith only [hmul]
  rw [mul_right_comm, ← pow_add, he, pow_add, mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ hz), mul_one]

theorem dist_bound {N : ℕ} (x g : Fin N) : Nat.dist g.val x.val ^ 2 ≤ N^2 := by
  apply Nat.pow_le_pow_left
  unfold Nat.dist
  omega

end CZ
