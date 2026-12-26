import Gen.Steps

namespace Gen

/-- Transport a step along equivalences of its inputs and indices. -/
theorem step_move {X Y Z H F R P X' Y' Z' F' P' : Type}
    [Fintype X] [Fintype Y] [Fintype H] [Fintype F] [Fintype X'] [Fintype Y'] [Fintype F']
    {M : X → Matrix Y Z ℚ} {K : X' → Matrix Y' Z' ℚ} (h : Step M H F R P)
    (ex : X' ≃ X) (ey : Y' ≃ Y) (ez : Z' ≃ Z) (ef : F' ≃ F) (ep : P' ≃ P)
    (hc : ∀ x y z, K x y z = M (ex x) (ey y) (ez z)) : Step K H F' R P' := by
  obtain ⟨A, A', B, he⟩ := h
  let ei := Equiv.prodCongr (Equiv.refl H) ef
  refine ⟨fun r v x i => A r (ep v) (ex x) (ei i),
    fun s w x i => A' s (ep w) (ex x) (ei i), fun t p y i => B t (ez p) (ey y) (ei i), ?_⟩
  intro r s t v w p q
  refine Eq.trans ?_ ((he r s t (ep v) (ep w) (ez p) (ez q)).trans ?_)
  · unfold form
    refine Fintype.sum_equiv ex _ _ fun x => ?_
    refine Fintype.sum_equiv ey _ _ fun y => ?_
    refine Fintype.sum_equiv ei _ _ fun i => ?_
    rw [hc]
  · have heq : (ep v, ez p) = (ep w, ez q) ↔ (v, p) = (w, q) := by
      change (ep.prodCongr ez) (v, p) = (ep.prodCongr ez) (w, q) ↔ (v, p) = (w, q)
      exact (ep.prodCongr ez).injective.eq_iff
    unfold CZ.target
    split <;> split <;> first | rfl | tauto

end Gen
