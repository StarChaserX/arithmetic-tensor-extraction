import Mathlib

namespace Gen

/-- Pick each new column outside the inverse images of the spans of the old columns. -/
private theorem common_columns {I Y Z : Type} [Fintype I] [Fintype Y] [Fintype Z]
    (K : I → Matrix Y Z ℚ) (d : ℕ) (h : ∀ i, d ≤ (K i).rank) :
    ∃ v : Fin d → Z → ℚ, ∀ i, LinearIndependent ℚ ((K i).mulVecLin ∘ v) := by
  induction d with
  | zero => exact ⟨0, fun _ => linearIndependent_empty_type⟩
  | succ n ih =>
    obtain ⟨v, hv⟩ := ih (fun i => Nat.le_of_succ_le (h i))
    let S i := Submodule.span ℚ (Set.range ((K i).mulVecLin ∘ v))
    let P i := (S i).comap (K i).mulVecLin
    have hP : ∀ i, P i ≠ ⊤ := by
      intro i he
      have hle : LinearMap.range (K i).mulVecLin ≤ S i :=
        LinearMap.range_le_iff_comap.mpr he
      have hs : Module.finrank ℚ (S i) = n :=
        (finrank_span_eq_card (hv i)).trans (Fintype.card_fin n)
      exact (Nat.not_succ_le_self n)
        ((h i).trans ((Submodule.finrank_mono hle).trans_eq hs))
    obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top P hP
    refine ⟨Fin.cons x v, fun i => ?_⟩
    rw [Fin.comp_cons]
    exact (hv i).fin_cons (hx i)

/-- A finite family of matrices of rank at least `d` admits a common right factor
and individual left factors compressing each matrix to the identity of size `d`. -/
theorem common_right {I Y Z : Type} [Fintype I] [Fintype Y] [Fintype Z]
    (K : I → Matrix Y Z ℚ) (d : ℕ) (h : ∀ i, d ≤ (K i).rank) :
    ∃ (V : Matrix Z (Fin d) ℚ) (W : I → Matrix (Fin d) Y ℚ),
      ∀ i, (W i * K i) * V = 1 := by
  classical
  obtain ⟨v, hv⟩ := common_columns K d h
  let V : Matrix Z (Fin d) ℚ := Matrix.of fun z j => v j z
  have hinj (i : I) : LinearMap.ker (K i * V).mulVecLin = ⊥ := by
    apply LinearMap.ker_eq_bot.mpr
    exact Matrix.mulVec_injective_iff.mpr (show LinearIndependent ℚ (K i * V).col from hv i)
  choose w hw using fun i => (K i * V).mulVecLin.exists_leftInverse_of_injective (hinj i)
  refine ⟨V, fun i => LinearMap.toMatrix' (w i), fun i => ?_⟩
  rw [Matrix.mul_assoc]
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
  exact hw i

end Gen
