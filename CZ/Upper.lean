import CZ.Defs

namespace CZ

/-- The extraction equations factor the identity on `P × Q` through `X × Y × J`. -/
theorem extract_bound {X Y J P Q : Type} [Fintype X] [Fintype Y] [Fintype J]
    [Fintype P] [Fintype Q] {c : X → Y → ℚ} (h : Extract c J P Q) :
    Fintype.card P * Fintype.card Q ≤ Fintype.card J * Fintype.card X * Fintype.card Y := by
  classical
  obtain ⟨A, A', B, B', heq⟩ := h
  let L : Matrix (P × Q) (X × Y × J) ℚ :=
    Matrix.of fun (v, p) (x, y, i) => c x y * A v x i * B p y i
  let R : Matrix (X × Y × J) (P × Q) ℚ :=
    Matrix.of fun (x, y, i) (w, q) => A' w x i * B' q y i
  have hLR : L * R = 1 := by
    apply Matrix.ext
    rintro ⟨v, p⟩ ⟨w, q⟩
    simpa only [Matrix.mul_apply, Fintype.sum_prod_type, L, R, Matrix.of_apply,
      Matrix.one_apply, Prod.mk.injEq, mul_assoc, mul_left_comm, mul_comm] using heq v w p q
  have hr := (Matrix.rank_mul_le_left L R).trans L.rank_le_card_width
  rw [hLR, Matrix.rank_one] at hr
  simpa only [Fintype.card_prod, mul_assoc, mul_left_comm, mul_comm] using hr

end CZ
