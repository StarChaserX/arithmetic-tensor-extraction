import CZ.Defs

namespace CZ

/-- Transport an extraction along equivalences of its inputs and indices. -/
theorem extract_equiv {X Y J P Q X' Y' J' P' Q' : Type}
    [Fintype X] [Fintype Y] [Fintype J] [Fintype X'] [Fintype Y'] [Fintype J']
    {c : X → Y → ℚ} {d : X' → Y' → ℚ} (h : Extract c J P Q)
    (ex : X' ≃ X) (ey : Y' ≃ Y) (ej : J' ≃ J) (ep : P' ≃ P) (eq : Q' ≃ Q)
    (hc : ∀ x y, d x y = c (ex x) (ey y)) : Extract d J' P' Q' := by
  obtain ⟨A, A', B, B', he⟩ := h
  refine ⟨fun v x i => A (ep v) (ex x) (ej i), fun w x i => A' (ep w) (ex x) (ej i),
    fun p y i => B (eq p) (ey y) (ej i), fun q y i => B' (eq q) (ey y) (ej i), ?_⟩
  intro v w p q
  refine Eq.trans ?_ ((he (ep v) (ep w) (eq p) (eq q)).trans ?_)
  · refine Fintype.sum_equiv ex _ _ fun x => ?_
    refine Fintype.sum_equiv ey _ _ fun y => ?_
    refine Fintype.sum_equiv ej _ _ fun i => ?_
    rw [hc]
  · classical
    exact if_congr (and_congr ep.injective.eq_iff eq.injective.eq_iff) rfl rfl

end CZ
