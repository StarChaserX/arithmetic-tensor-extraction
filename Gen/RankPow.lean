import Gen.Factor

namespace Gen

/-- Tensor products of slices with one index chosen for each coordinate. -/
noncomputable def mpow {X Y Z : Type} (M : X → Matrix Y Z ℚ) (n : ℕ) (x : Fin n → X) :
    Matrix (Fin n → Y) (Fin n → Z) ℚ :=
  Matrix.of fun y z => ∏ i, M (x i) (y i) (z i)

section
variable {ι : Type} [Fintype ι] {A B C : ι → Type}

/-- Intermediate coordinates may have different dimensions. -/
private noncomputable def tensorMat (M : ∀ i, Matrix (A i) (B i) ℚ) :
    Matrix (∀ i, A i) (∀ i, B i) ℚ :=
  Matrix.of fun a b => ∏ i, M i (a i) (b i)

private theorem tensorMat_mul [DecidableEq ι] [∀ i, Fintype (B i)]
    (L : ∀ i, Matrix (A i) (B i) ℚ) (R : ∀ i, Matrix (B i) (C i) ℚ) :
    tensorMat L * tensorMat R = tensorMat (fun i => L i * R i) := by
  ext a c
  simp only [tensorMat, Matrix.mul_apply, Matrix.of_apply, ← Finset.prod_mul_distrib,
    Fintype.prod_sum]

private theorem tensorMat_one [DecidableEq ι] [∀ i, DecidableEq (A i)] :
    tensorMat (fun i => (1 : Matrix (A i) (A i) ℚ)) = 1 := by
  ext a b
  simp only [tensorMat, Matrix.of_apply, Matrix.one_apply, Fintype.prod_boole, funext_iff]

private theorem tensorMat_rank [DecidableEq ι] [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
    (M : ∀ i, Matrix (A i) (B i) ℚ) :
    (tensorMat M).rank = ∏ i, (M i).rank := by
  have hcard : Fintype.card (∀ i, Fin (M i).rank) = ∏ i, (M i).rank := by
    simp only [Fintype.card_pi, Fintype.card_fin]
  rw [← hcard]
  apply le_antisymm
  · choose L R h using fun i => factor (M i)
    have heq : tensorMat M = tensorMat L * tensorMat R := by
      rw [tensorMat_mul, ← funext h]
    rw [heq]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)
  · choose L R h using fun i => compress (M i) le_rfl
    have heq : tensorMat L * tensorMat M * tensorMat R = 1 := by
      rw [tensorMat_mul, tensorMat_mul, funext h, tensorMat_one]
    have hle := (Matrix.rank_mul_le_left (tensorMat L * tensorMat M) (tensorMat R)).trans
      (Matrix.rank_mul_le_right _ _)
    rwa [heq, Matrix.rank_one] at hle

end

/-- The rank of the product over all coordinates is the product of the slice ranks. -/
theorem mpow_rank {X Y Z : Type} [Fintype Y] [Fintype Z]
    (M : X → Matrix Y Z ℚ) (n : ℕ) (x : Fin n → X) :
    (mpow M n x).rank = ∏ i, (M (x i)).rank :=
  tensorMat_rank (A := fun _ : Fin n => Y) (B := fun _ => Z) (fun i => M (x i))

end Gen
