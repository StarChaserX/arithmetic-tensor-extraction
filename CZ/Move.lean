import CZ.Defs

namespace CZ

/-- Transport a step along equivalences of its inputs and indices. -/
theorem step_move {X Y H F R P X' Y' F' P' : Type}
    [Fintype X] [Fintype H] [Fintype F] [Fintype X'] [Fintype F']
    {c : X → Y → ℚ} {d : X' → Y' → ℚ} (h : Step c H F R P)
    (ex : X' ≃ X) (ey : Y' ≃ Y) (ef : F' ≃ F) (ep : P' ≃ P)
    (hc : ∀ x y, d x y = c (ex x) (ey y)) : Step d H F' R P' := by
  obtain ⟨A, A', B, he⟩ := h
  let ei := Equiv.prodCongr (Equiv.refl H) ef
  refine ⟨fun r v x i => A r (ep v) (ex x) (ei i),
    fun s w x i => A' s (ep w) (ex x) (ei i), fun t y i => B t (ey y) (ei i), ?_⟩
  intro r s t v w y
  refine Eq.trans ?_ ((he r s t (ep v) (ep w) (ey y)).trans ?_)
  · unfold form
    refine Fintype.sum_equiv ex _ _ fun x => ?_
    refine Fintype.sum_equiv ei _ _ fun i => ?_
    rw [hc]
  · classical
    unfold target
    exact if_congr (and_congr Iff.rfl (and_congr Iff.rfl ep.injective.eq_iff)) rfl rfl

end CZ
