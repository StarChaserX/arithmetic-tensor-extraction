import Gen.Diagonal
import Gen.Minor
import Gen.Steps

namespace Gen

theorem cz_helper : Helper (diag CZ.sign) (Fin 2) := by
  refine minor_helper (diag CZ.sign) 0 1 (fun _ => 1) 0 1 ?_
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, diag, Matrix.diagonal_apply, CZ.sign]

/-- Preserve a scalar step by restricting its extra output index to the diagonal. -/
theorem diag_step {X Y H F R P : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    [Fintype H] [Fintype F] {c : X → Y → ℚ} (h : CZ.Step c H F R P) :
    Step (diag c) H F R P := by
  classical
  obtain ⟨A, A', B, hB⟩ := h
  refine ⟨A, A', fun t p y i => if p = y then B t p i else 0, ?_⟩
  intro r s t v w p q
  unfold form
  calc
    _ = ∑ x, ∑ i, c x q * A r v x i * A' s w x i * (if p = q then B t p i else 0) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_eq_single q]
      · simp [diag]
      · intro y _ hy
        simp [diag, Matrix.diagonal_apply_ne _ hy]
      · simp
    _ = _ := by
      by_cases hpq : p = q
      · subst q
        simpa [CZ.target, CZ.form] using hB r s t v w p
      · simp [hpq, CZ.target]

end Gen
