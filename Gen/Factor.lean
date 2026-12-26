import Mathlib

namespace Gen

/-- Factor through coordinates on the image of the matrix. -/
theorem factor {Y Z : Type} [Fintype Y] [Fintype Z] (M : Matrix Y Z ℚ) :
    ∃ (L : Matrix Y (Fin M.rank) ℚ) (R : Matrix (Fin M.rank) Z ℚ), M = L * R := by
  classical
  let e : LinearMap.range M.mulVecLin ≃ₗ[ℚ] (Fin M.rank → ℚ) :=
    (Module.finBasis ℚ (LinearMap.range M.mulVecLin)).equivFun
  let L := (LinearMap.range M.mulVecLin).subtype.comp e.symm.toLinearMap
  let R := e.toLinearMap.comp M.mulVecLin.rangeRestrict
  refine ⟨LinearMap.toMatrix' L, LinearMap.toMatrix' R, ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix']
  apply LinearMap.ext
  intro x
  change M.mulVecLin x = ↑(e.symm (e (M.mulVecLin.rangeRestrict x)))
  rw [e.symm_apply_apply]
  rfl

/-- Project the image onto its first `d` coordinates and split the resulting surjection. -/
theorem compress {Y Z : Type} [Fintype Y] [Fintype Z] (M : Matrix Y Z ℚ)
    {d : ℕ} (h : d ≤ M.rank) :
    ∃ (L : Matrix (Fin d) Y ℚ) (R : Matrix Z (Fin d) ℚ), L * M * R = 1 := by
  classical
  let e : LinearMap.range M.mulVecLin ≃ₗ[ℚ] (Fin M.rank → ℚ) :=
    (Module.finBasis ℚ (LinearMap.range M.mulVecLin)).equivFun
  let p := LinearMap.funLeft ℚ ℚ (Fin.castLE h)
  have hp : Function.Surjective p :=
    LinearMap.funLeft_surjective_of_injective _ _ _ (Fin.castLE_injective h)
  obtain ⟨L, hL⟩ := (p.comp e.toLinearMap).exists_extend
  have hs : Function.Surjective (L.comp M.mulVecLin) := by
    have he : L.comp M.mulVecLin = (p.comp e.toLinearMap).comp M.mulVecLin.rangeRestrict := by
      rw [← hL]
      rfl
    rw [he]
    exact (hp.comp e.surjective).comp (LinearMap.range_eq_top.mp M.mulVecLin.range_rangeRestrict)
  obtain ⟨R, hR⟩ := (L.comp M.mulVecLin).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hs)
  refine ⟨LinearMap.toMatrix' L, LinearMap.toMatrix' R, ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix',
    Matrix.toLin'_toMatrix', Matrix.toLin'_one]
  exact hR

end Gen
