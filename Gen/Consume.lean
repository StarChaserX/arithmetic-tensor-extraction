import Gen.Steps

namespace Gen

private theorem expand_helper {I : Type} [Fintype I]
    (c d : ℚ) (A A' B E E' G : I → ℚ) (e : ℚ) :
    c * d * (∑ i, A i * E i) * (∑ j, A' j * E' j) * (∑ k, B k * G k) * e =
      ∑ i, ∑ j, ∑ k, (c * A i * A' j * B k * e) * (d * E i * E' j * G k) := by
  conv_lhs => lhs; lhs; lhs; rw [Finset.mul_sum]
  rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => lhs; lhs; rw [Finset.mul_sum]
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ac_rfl

private theorem reorder_helper {X Y Z U V I : Type}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype I]
    (f : X × U → Y × V → Z → I → I → I → ℚ) :
    (∑ x, ∑ y, ∑ z, ∑ i, ∑ j, ∑ k, f x y z i j k) =
      ∑ u, ∑ v, ∑ i, ∑ j, ∑ k, ∑ x, ∑ y, ∑ z, f (x,u) (y,v) z i j k := by
  let e : (U × V × I × I × I × X × Y × Z) ≃ ((X × U) × (Y × V) × Z × I × I × I) :=
    ⟨fun ⟨u, v, i, j, k, x, y, z⟩ => ((x,u), (y,v), z, i, j, k),
     fun ⟨(x,u), (y,v), z, i, j, k⟩ => (u, v, i, j, k, x, y, z),
     fun _ => rfl, fun _ => rfl⟩
  simpa only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk] using
    (Equiv.sum_comp e (fun q => f q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2)).symm

/-- The helper identifies the three intermediate labels in a step. -/
theorem consume {X Y Z U V W H F R P : Type}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype U] [Fintype V] [Fintype W]
    [Fintype H] [Fintype F] [Nonempty R]
    {M : X → Matrix Y Z ℚ} {K : U → Matrix V W ℚ}
    (h : Helper M (H × F)) (g : Step K H F R P) : Pure (times M K) P W := by
  classical
  obtain ⟨A, A', B, D, hm⟩ := h
  obtain ⟨E, E', G, hk⟩ := g
  let r := Classical.arbitrary R
  refine ⟨fun v x => ∑ i, A i x.1 * E r v x.2 i,
    fun w x => ∑ i, A' i x.1 * E' r w x.2 i,
    fun p y => ∑ i, B i y.1 * G r p y.2 i,
    fun q z => if z.2 = q then D z.1 else 0, ?_⟩
  intro v w p q
  have inner (i j k : H × F) (c : ℚ) :
      (∑ x, ∑ y, ∑ z, (M x y z * A i x * A' j x * B k y * D z) * c) =
        if i = k then (if i = j then c else 0) else 0 := by
    simpa only [Finset.sum_mul, ite_mul, one_mul, zero_mul, ← ite_and, and_comm] using
      congrArg (· * c) (hm i j k)
  simp only [times, Matrix.of_apply, Fintype.sum_prod_type (α₁ := Z) (α₂ := W),
    mul_ite, mul_zero, Fintype.sum_ite_eq']
  simp_rw [expand_helper]
  rw [reorder_helper]
  simp_rw [inner, Fintype.sum_ite_eq]
  simpa only [form, CZ.target, Prod.mk.injEq, eq_self, true_and] using hk r r r v w p q

end Gen
