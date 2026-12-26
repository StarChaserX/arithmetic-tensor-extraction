import CZ.Defs

namespace CZ

/-- A step is invariant under reindexing its auxiliary product. -/
theorem step_aux {X Y H F R P H' F' : Type} [Fintype X] [Fintype H] [Fintype F]
    [Fintype H'] [Fintype F'] {c : X → Y → ℚ} (h : Step c H F R P)
    (e : H' × F' ≃ H × F) : Step c H' F' R P := by
  obtain ⟨A, A', B, heq⟩ := h
  refine ⟨fun r v x i => A r v x (e i), fun s w x i => A' s w x (e i),
    fun t y i => B t y (e i), ?_⟩
  intro r s t v w y
  rw [← heq r s t v w y]
  unfold form
  refine Finset.sum_congr rfl fun x _ => ?_
  exact Fintype.sum_equiv e _ _ fun _ => rfl

end CZ
