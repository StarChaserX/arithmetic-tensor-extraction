import CZ.Defs
import CZ.Square

namespace CZ

/-- For fixed labels, interpolation retains exactly the terms satisfying the
additive constraint. Their exponent is the squared distance from `g` to `x`. -/
theorem inner_sum {N : ℕ} {I : Type} [Fintype I] (b : I → ℚ) (a : ℕ → I → ℚ)
    (hm : ∀ r p : ℕ, r ≤ 2*N-1 → p ≤ 2*N-1 →
      (∑ i, a r i * b i ^ p) = if r = p then (1 : ℚ) else 0)
    (x v w g : Fin N) (c₁ c₂ z : ℚ) (hz : z ≠ 0) :
    (∑ i, c₁ * (b i ^ v.val * z ^ (2*x.val*v.val)) *
      (a (x.val+w.val) i * (z ^ (x.val*x.val + 2*x.val*w.val))⁻¹) *
      (b i ^ g.val * z ^ (g.val*g.val) * c₂⁻¹)) =
    (if x.val+w.val = v.val+g.val then c₁/c₂ else 0) * z ^ (Nat.dist g.val x.val ^ 2) := by
  calc
    _ = c₁/c₂ * (z ^ (2*x.val*v.val) * (z ^ (x.val*x.val + 2*x.val*w.val))⁻¹ *
          z ^ (g.val*g.val)) * (∑ i, a (x.val+w.val) i * b i ^ (v.val+g.val)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [div_eq_mul_inv, pow_add (b i)]
      ring
    _ = _ := by
      rw [hm (x.val+w.val) (v.val+g.val) (by omega) (by omega)]
      by_cases h : x.val+w.val = v.val+g.val
      · simp only [if_pos h, mul_one, square_exp x.val v.val w.val g.val h z hz]
      · simp only [if_neg h, mul_zero, zero_mul]

end CZ
