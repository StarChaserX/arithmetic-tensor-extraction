import Gen.Defs

namespace Gen

/-- Transport a pure extraction along equivalences of the three input and two output indices. -/
theorem pure_equiv {X Y Z P Q X' Y' Z' P' Q' : Type}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype X'] [Fintype Y'] [Fintype Z']
    {M : X → Matrix Y Z ℚ} {K : X' → Matrix Y' Z' ℚ} (h : Pure M P Q)
    (ex : X' ≃ X) (ey : Y' ≃ Y) (ez : Z' ≃ Z) (ep : P' ≃ P) (eq : Q' ≃ Q)
    (hc : ∀ x y z, K x y z = M (ex x) (ey y) (ez z)) : Pure K P' Q' := by
  obtain ⟨A, A', B, D, he⟩ := h
  refine ⟨fun v x => A (ep v) (ex x), fun w x => A' (ep w) (ex x),
    fun p y => B (eq p) (ey y), fun q z => D (eq q) (ez z), ?_⟩
  intro v w p q
  refine Eq.trans ?_ ((he (ep v) (ep w) (eq p) (eq q)).trans ?_)
  · refine Fintype.sum_equiv ex _ _ fun x => ?_
    refine Fintype.sum_equiv ey _ _ fun y => ?_
    refine Fintype.sum_equiv ez _ _ fun z => ?_
    rw [hc]
  · classical
    exact if_congr (and_congr ep.injective.eq_iff eq.injective.eq_iff) rfl rfl

/-- Transposing every slice exchanges the two witnesses indexed by Q. -/
theorem pure_flip {X Y Z P Q : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {M : X → Matrix Y Z ℚ} (h : Pure M P Q) : Pure (flip M) P Q := by
  obtain ⟨A, A', B, D, he⟩ := h
  refine ⟨A, A', D, B, ?_⟩
  intro v w p q
  refine Eq.trans ?_ ((he v w q p).trans ?_)
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    refine Finset.sum_congr rfl fun z _ => ?_
    exact mul_right_comm _ _ _
  · classical
    exact if_congr (and_congr Iff.rfl eq_comm) rfl rfl

end Gen
