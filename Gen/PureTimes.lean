import Gen.Defs

namespace Gen

/-- The product of two pure extractions has the product of their index sets. -/
theorem pure_times {X Y Z U V W P Q R S : Type}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype W]
    {M : X → Matrix Y Z ℚ} {K : U → Matrix V W ℚ}
    (h : Pure M P Q) (g : Pure K R S) : Pure (times M K) (P × R) (Q × S) := by
  classical
  obtain ⟨A, A', B, D, hm⟩ := h
  obtain ⟨E, E', F, G, hk⟩ := g
  refine ⟨fun v x => A v.1 x.1 * E v.2 x.2,
    fun w x => A' w.1 x.1 * E' w.2 x.2,
    fun p y => B p.1 y.1 * F p.2 y.2,
    fun q z => D q.1 z.1 * G q.2 z.2, ?_⟩
  intro v w p q
  trans ∑ x : X × U, ∑ y : Y × V, ∑ z : Z × W,
    (M x.1 y.1 z.1 * A v.1 x.1 * A' w.1 x.1 * B p.1 y.1 * D q.1 z.1) *
    (K x.2 y.2 z.2 * E v.2 x.2 * E' w.2 x.2 * F p.2 y.2 * G q.2 z.2)
  · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun z _ => ?_
    simp only [times, Matrix.of_apply]
    ac_rfl
  · simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul, hm, hk]
    simp only [Prod.ext_iff, ite_mul, one_mul, zero_mul, ← ite_and,
      and_assoc, and_left_comm]

end Gen
