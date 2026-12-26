import Gen.Defs
import Gen.Reindex
import Gen.Factor

namespace Gen

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

/-- Each nonzero coefficient contributes the full rank of the common slice. -/
private theorem prop_mass (M : X → Matrix Y Z ℚ) (P : Matrix Y Z ℚ) (c : X → ℚ)
    (h : ∀ x, M x = c x • P) :
    mass M = (Finset.univ.filter fun x => c x ≠ 0).card * P.rank := by
  classical
  calc
    mass M = ∑ x, if c x ≠ 0 then P.rank else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [h]
      by_cases hx : c x ≠ 0
      · rw [if_pos hx, Matrix.rank, Matrix.rank, ← Matrix.toLin'_apply', map_smul,
          LinearMap.range_smul _ _ hx, Matrix.toLin'_apply']
      · simp [not_ne_iff.mp hx]
    _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]

/-- On the support, normalize one leg by the reciprocal scalar and compress the
common matrix on the remaining two legs. -/
private theorem prop_pure (M : X → Matrix Y Z ℚ) (P : Matrix Y Z ℚ) (c : X → ℚ)
    (h : ∀ x, M x = c x • P) (S : Finset X) (hc : ∀ x ∈ S, c x ≠ 0) :
    Pure M S (Fin P.rank) := by
  classical
  obtain ⟨L, R, hLR⟩ := compress P le_rfl
  refine ⟨fun v x => if x = v.val then (c x)⁻¹ else 0,
    fun w x => if x = w.val then 1 else 0, fun p y => L p y, fun q z => R z q, ?_⟩
  intro v w p q
  rw [Finset.sum_eq_single_of_mem v.val (Finset.mem_univ _)]
  · by_cases hvw : v = w
    · subst w
      simp only [if_true, mul_one, h, Matrix.smul_apply, smul_eq_mul, true_and]
      have he := congrArg (fun A : Matrix (Fin P.rank) (Fin P.rank) ℚ => A p q) hLR
      simp only [Matrix.mul_apply, Finset.sum_mul, Matrix.one_apply] at he
      rw [Finset.sum_comm]
      refine Eq.trans ?_ he
      refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
      rw [mul_comm (c v.val), mul_inv_cancel_right₀ (hc v.val v.property),
        mul_comm (P y z)]
    · have hne : v.val ≠ w.val := fun e => hvw (Subtype.ext e)
      simp [hne, hvw]
  · intro x _ hx
    simp [hx]

/-- Proportional slices attain the total rank already at one copy. -/
theorem prop_achieve (M : X → Matrix Y Z ℚ) (hs : 0 < mass M)
    (P : Matrix Y Z ℚ) (c : X → ℚ) (h : ∀ x, M x = c x • P) : Achieve M := by
  classical
  let S := Finset.univ.filter fun x => c x ≠ 0
  have hm : mass M = S.card * P.rank := prop_mass M P c h
  rw [hm] at hs
  have hS := Nat.pos_of_mul_pos_right hs
  have hP := Nat.pos_of_mul_pos_left hs
  intro a ha
  refine ⟨1, S.card, P.rank, by decide, hS, hP, ?_, ?_⟩
  · have hp := prop_pure M P c h S (fun _ hx => (Finset.mem_filter.mp hx).2)
    apply pure_equiv hp (Equiv.funUnique (Fin 1) X) (Equiv.funUnique (Fin 1) Y)
      (Equiv.funUnique (Fin 1) Z) S.equivFin.symm (Equiv.refl _)
    intro x y z
    exact Fin.prod_univ_one (fun i => M (x i) (y i) (z i))
  · simpa only [Nat.cast_one, div_one, ← hm] using ha

end Gen
