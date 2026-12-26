import Gen.Diagonal
import CZ.Parameter

namespace Gen

theorem diag_ex {X Y J P Q : Type} [Fintype X] [Fintype Y] [Fintype J] [DecidableEq Y]
    (c : X → Y → ℚ) : Ex (diag c) J P Q ↔ CZ.Extract c J P Q := by
  have collapse (y : Y) (f : Y → J → ℚ) :
      (∑ z, ∑ i, if y = z then f z i else 0) = ∑ i, f y i := by
    rw [Finset.sum_comm]
    simp
  simp only [Ex, CZ.Extract, diag, Matrix.diagonal_apply, ite_mul, zero_mul, collapse]

theorem param_rates (κ : ℚ) : rates (diag (CZ.signK κ)) = CZ.ratesK κ := by
  funext η
  simp only [rates, diag_pow, diag_ex, CZ.ratesK]

theorem param_mass (κ : ℚ) (h : κ ≠ 0) : mass (diag (CZ.signK κ)) = 4 := by
  have hne (x y : Fin 2) : CZ.signK κ x y ≠ 0 := by
    unfold CZ.signK
    split <;> simp [h]
  rw [diag_mass]
  norm_num [Fintype.card_subtype, hne, Fintype.card_prod]

end Gen
