import Mathlib

namespace Gen

open Matrix

/-- Polarize the vanishing minor at two basis vectors. -/
private theorem polarize_minor {Y Z : Type} [Fintype Z] (P Q : Matrix Y Z ℚ)
    (h : ∀ (v : Z → ℚ) (a b : Y),
      (P *ᵥ v) a * (Q *ᵥ v) b = (P *ᵥ v) b * (Q *ᵥ v) a)
    (i k : Y) (j l : Z) :
    P i j * Q k l + P i l * Q k j = P k j * Q i l + P k l * Q i j := by
  classical
  have hj := h (Pi.single j 1) i k
  have hl := h (Pi.single l 1) i k
  have hjl := h (Pi.single j 1 + Pi.single l 1) i k
  simp only [mulVec_add, mulVec_single_one, Pi.add_apply, Matrix.col, transpose_apply] at hj hl hjl
  linear_combination hjl - hj - hl

/-- Either the family spans at most one dimension, or contracting a common
vector on one side exhibits a nonzero two-by-two minor. -/
theorem matrix_cases {X Y Z : Type} [Fintype Y] [Fintype Z] (M : X → Matrix Y Z ℚ) :
    (∃ (P : Matrix Y Z ℚ) (c : X → ℚ), ∀ x, M x = c x • P) ∨
    (∃ (x x' : X) (v : Z → ℚ) (a b : Y),
      (M x *ᵥ v) a * (M x' *ᵥ v) b ≠ (M x *ᵥ v) b * (M x' *ᵥ v) a) ∨
    (∃ (x x' : X) (v : Y → ℚ) (a b : Z),
      ((M x)ᵀ *ᵥ v) a * ((M x')ᵀ *ᵥ v) b ≠ ((M x)ᵀ *ᵥ v) b * ((M x')ᵀ *ᵥ v) a) := by
  classical
  refine or_iff_not_imp_right.mpr ?_
  intro h
  push_neg at h
  obtain ⟨hr, hc⟩ := h
  by_cases hn : ∃ (x : X) (i : Y) (j : Z), M x i j ≠ 0
  · obtain ⟨x₀, i, j, hn⟩ := hn
    refine ⟨M x₀, fun x => M x i j / M x₀ i j, fun x => ?_⟩
    ext k l
    rw [smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hn]
    have h₁ := polarize_minor _ _ (hr x x₀) k i l j
    have h₂ := polarize_minor _ _ (hc x x₀) l j k i
    simp only [transpose_apply] at h₂
    linear_combination (h₁ + h₂) / 2
  · push_neg at hn
    refine ⟨0, fun _ => 0, fun x => ?_⟩
    ext i j
    simp [hn]

end Gen
