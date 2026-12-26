import Gen.Defs
import Gen.Factor

namespace Gen

theorem pure_ex {X Y Z P Q : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {M : X → Matrix Y Z ℚ} (h : Pure M P Q) : Ex M (Fin 1) P Q := by
  obtain ⟨A, A', B, D, heq⟩ := h
  refine ⟨fun v x _ => A v x, fun w x _ => A' w x, fun p y _ => B p y,
    fun q z _ => D q z, ?_⟩
  intro v w p q
  simpa only [Fintype.sum_unique] using heq v w p q

private theorem reorder {R J Y Z : Type} [Fintype R] [Fintype J] [Fintype Y] [Fintype Z]
    (f : R → J → Y → Z → ℚ) :
    (∑ r, ∑ i, ∑ y, ∑ z, f r i y z) = ∑ y, ∑ z, ∑ i, ∑ r, f r i y z := by
  rw [Finset.sum_comm]
  simpa only [Fintype.sum_prod_type] using
    (Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (ir : J × R) (yz : Y × Z) => f ir.2 ir.1 yz.1 yz.2))

/-- Each shared index contributes at most the sum of the ranks of the blocks. -/
theorem ex_bound {X Y Z J P Q : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [Fintype J] [Fintype P] [Fintype Q] {M : X → Matrix Y Z ℚ} (h : Ex M J P Q) :
    Fintype.card P * Fintype.card Q ≤ Fintype.card J * mass M := by
  classical
  obtain ⟨A, A', B, D, heq⟩ := h
  choose U V hUV using fun x => factor (M x)
  have hentry (x : X) (y : Y) (z : Z) :
      M x y z = ∑ r, U x y r * V x r z :=
    (congrArg (fun N : Matrix Y Z ℚ => N y z) (hUV x)).trans (Matrix.mul_apply ..)
  let L : Matrix (P × Q) (J × Σ x, Fin (M x).rank) ℚ :=
    Matrix.of fun (v, p) (i, ⟨x, r⟩) => ∑ y, U x y r * A v x i * B p y i
  let R : Matrix (J × Σ x, Fin (M x).rank) (P × Q) ℚ :=
    Matrix.of fun (i, ⟨x, r⟩) (w, q) => ∑ z, V x r z * A' w x i * D q z i
  have hLR : L * R = 1 := by
    apply Matrix.ext
    rintro ⟨v, p⟩ ⟨w, q⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type_right, Fintype.sum_sigma,
      L, R, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq, Finset.sum_mul_sum]
    refine Eq.trans ?_ (heq v w p q)
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [reorder]
    simp only [hentry, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ =>
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
    ac_rfl
  have hr := (Matrix.rank_mul_le_left L R).trans L.rank_le_card_width
  rw [hLR, Matrix.rank_one] at hr
  simpa only [Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin, mass] using hr

end Gen
