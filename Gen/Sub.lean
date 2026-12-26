import Gen.Defs

namespace Gen

/-- Lift an extraction from selected slices after a common right multiplication. -/
theorem pure_sub {X Y Z U W P Q : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype U] [Fintype W] {M : X → Matrix Y Z ℚ} {K : U → Matrix Y W ℚ}
    (f : U ↪ X) (D : Matrix Z W ℚ) (hc : ∀ u, M (f u) * D = K u)
    (h : Pure K P Q) : Pure M P Q := by
  obtain ⟨A, A', B, E, he⟩ := h
  refine ⟨fun v => Function.extend f (A v) 0, fun w => Function.extend f (A' w) 0,
    B, fun q z => ∑ i, D z i * E q i, ?_⟩
  intro v w p q
  refine Eq.trans ?_ (he v w p q)
  symm
  refine Fintype.sum_of_injective f f.injective _ _ ?_ ?_
  · intro x hx
    simp [Function.extend_apply' (f := ⇑f) (A v) (0 : X → ℚ) x hx]
  · intro u
    simp only [← hc u, f.injective.extend_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    ac_rfl

end Gen
