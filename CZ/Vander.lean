import Mathlib

namespace CZ

/-- The rows of an inverse Vandermonde matrix recover individual coefficients
from evaluations at the nonzero nodes `1, …, d + 1`. -/
theorem moments (d : ℕ) :
    ∃ z : Fin (d + 1) → ℚ, (∀ i, z i ≠ 0) ∧
      ∃ a : ℕ → Fin (d + 1) → ℚ, ∀ r p : ℕ, r ≤ d → p ≤ d →
        (∑ i, a r i * z i ^ p) = if r = p then (1 : ℚ) else 0 := by
  let z : Fin (d + 1) → ℚ := fun i => (i.val : ℚ) + 1
  have hz : Function.Injective z := by
    intro i j h
    apply Fin.ext
    exact_mod_cast add_right_cancel (show (i.val : ℚ) + 1 = (j.val : ℚ) + 1 from h)
  have hV : IsUnit (Matrix.vandermonde z).det :=
    isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hz)
  refine ⟨z, fun i => by dsimp [z]; positivity,
    fun r i => if h : r ≤ d then (Matrix.vandermonde z)⁻¹ ⟨r, Nat.lt_succ_of_le h⟩ i
      else 0, ?_⟩
  intro r p hr hp
  have entry := congrArg
    (fun M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ =>
      M ⟨r, Nat.lt_succ_of_le hr⟩ ⟨p, Nat.lt_succ_of_le hp⟩)
    (Matrix.nonsing_inv_mul (Matrix.vandermonde z) hV)
  simpa only [dif_pos hr, Matrix.mul_apply, Matrix.vandermonde_apply,
    Matrix.one_apply, Fin.mk.injEq] using entry

end CZ
