import Gen.Steps

namespace Gen

private theorem expand_channels {R : Type} [Fintype R]
    (c d : ℚ) (A A' B D D' E : R → ℚ) :
    c * d * (∑ r, A r * D r) * (∑ s, A' s * D' s) * (∑ t, B t * E t) =
      ∑ r, ∑ s, ∑ t, (c * A r * A' s * B t) * (d * D r * D' s * E t) := by
  conv_lhs => lhs; lhs; rw [Finset.mul_sum]
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  conv_lhs => lhs; rw [Finset.mul_sum]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  ac_rfl

-- Keep r, s and t independent until summing out the first form in x, y and i.
private theorem reorder_channels {X Y U V H F G R : Type}
    [Fintype X] [Fintype Y] [Fintype U] [Fintype V]
    [Fintype H] [Fintype F] [Fintype G] [Fintype R]
    (z : X × U → Y × V → H × F × G → R → R → R → ℚ) :
    (∑ xu, ∑ yv, ∑ i, ∑ r, ∑ s, ∑ t, z xu yv i r s t) =
      ∑ u, ∑ v, ∑ g, ∑ r, ∑ s, ∑ t, ∑ x, ∑ y, ∑ i : H × F,
        z (x, u) (y, v) (i.1, i.2, g) r s t := by
  let e : (U × V × G × R × R × R × X × Y × H × F) ≃
      ((X × U) × (Y × V) × (H × F × G) × R × R × R) :=
    ⟨fun ⟨u, v, g, r, s, t, x, y, h, f⟩ => ((x, u), (y, v), (h, f, g), r, s, t),
     fun ⟨(x, u), (y, v), (h, f, g), r, s, t⟩ => (u, v, g, r, s, t, x, y, h, f),
     fun _ => rfl, fun _ => rfl⟩
  simpa only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk] using
    (Equiv.sum_comp e (fun q =>
      z q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2)).symm

open Classical in
private theorem sum_target {R P : Type} [Fintype R] (v w : P) (f : R → R → R → ℚ) :
    (∑ r, ∑ s, ∑ t, CZ.target r s t v w * f r s t) =
      if v = w then ∑ r, f r r r else 0 := by
  by_cases h : v = w
  · rw [if_pos h]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single r]
    · simp [CZ.target, h]
    · intro s _ hs
      simp [CZ.target, Ne.symm hs]
    · simp
  · simp [CZ.target, h]

/-- Compose two steps by summing over their shared intermediate index. -/
theorem step_comp {X Y Z U V W H F R P G S Q : Type}
    [Fintype X] [Fintype Y] [Fintype U] [Fintype V]
    [Fintype H] [Fintype F] [Fintype R] [Fintype G]
    {M : X → Matrix Y Z ℚ} {K : U → Matrix V W ℚ}
    (h : Step M H F R P) (k : Step K R G S Q) :
    Step (times M K) H (F × G) S (P × Q) := by
  classical
  obtain ⟨A, A', B, ha⟩ := h
  obtain ⟨D, D', E, hd⟩ := k
  refine ⟨fun a v x i => ∑ r, A r v.1 x.1 (i.1, i.2.1) * D a v.2 x.2 (r, i.2.2),
    fun b w x i => ∑ s, A' s w.1 x.1 (i.1, i.2.1) * D' b w.2 x.2 (s, i.2.2),
    fun e p y i => ∑ t, B t p.1 y.1 (i.1, i.2.1) * E e p.2 y.2 (t, i.2.2), ?_⟩
  intro a b e v w p q
  have inner (r s t : R) (z : ℚ) :
      (∑ x, ∑ y, ∑ i, (M x y q.1 * A r v.1 x i * A' s w.1 x i * B t p.1 y i) * z) =
        CZ.target r s t (v.1, p.1) (w.1, q.1) * z := by
    simpa only [form, Finset.sum_mul] using congrArg (· * z) (ha r s t v.1 w.1 p.1 q.1)
  simp only [form, times, Matrix.of_apply]
  simp_rw [expand_channels]
  rw [reorder_channels]
  simp_rw [inner, sum_target]
  by_cases hv : v.1 = w.1
  · by_cases hp : p.1 = q.1
    · simpa only [form, Fintype.sum_prod_type_right, CZ.target, Prod.ext_iff, hv, hp,
        true_and, if_true] using hd a b e v.2 w.2 p.2 q.2
    · simp [CZ.target, Prod.ext_iff, hp]
  · simp [CZ.target, Prod.ext_iff, hv]

end Gen
