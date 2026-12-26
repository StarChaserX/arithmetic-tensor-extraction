import Gen.Defs

namespace Gen

variable {X Y Z U W : Type} [Fintype Z]

/-- Select distinct slices and apply the same column map to each of them. -/
def Sub (M : X → Matrix Y Z ℚ) (K : U → Matrix Y W ℚ) : Prop :=
  ∃ (f : U ↪ X) (D : Matrix Z W ℚ), ∀ u, M (f u) * D = K u

variable {M : X → Matrix Y Z ℚ} {K : U → Matrix Y W ℚ}

theorem sub_pow (h : Sub M K) (n : ℕ) : Sub (powM M n) (powM K n) := by
  obtain ⟨f, D, hf⟩ := h
  refine ⟨⟨fun u i => f (u i), fun _ _ e => funext fun i => f.injective (congrFun e i)⟩,
    Matrix.of fun z w => ∏ i, D (z i) (w i), ?_⟩
  intro u
  rw [← funext hf]
  apply Matrix.ext
  intro y w
  simp only [powM, Matrix.mul_apply, Matrix.of_apply, Fintype.prod_sum,
    Finset.prod_mul_distrib, Function.Embedding.coeFn_mk]

theorem sub_left {T A B : Type} [Fintype B] (L : T → Matrix A B ℚ) (h : Sub M K) :
    Sub (times L M) (times L K) := by
  classical
  obtain ⟨f, D, hf⟩ := h
  refine ⟨(Function.Embedding.refl T).prodMap f,
    Matrix.of fun bz bw => if bz.1 = bw.1 then D bz.2 bw.2 else 0, ?_⟩
  rintro ⟨t, u⟩
  apply Matrix.ext
  rintro ⟨a, y⟩ ⟨b, w⟩
  simp [times, Matrix.mul_apply, Fintype.sum_prod_type_right, ← hf, Finset.mul_sum,
    mul_assoc]

end Gen
