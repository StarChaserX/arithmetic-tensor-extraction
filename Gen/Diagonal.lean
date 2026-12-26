import Gen.Defs

noncomputable section
open Classical
namespace Gen

variable {X Y : Type} [DecidableEq Y]

def diag (c : X → Y → ℚ) (x : X) : Matrix Y Y ℚ := Matrix.diagonal (c x)

theorem diag_pow (c : X → Y → ℚ) (k : ℕ) :
    powM (diag c) k = diag (CZ.power c k) := by
  funext x
  ext y z
  by_cases h : y = z
  · subst z
    simp [powM, diag, CZ.power]
  · simp only [powM, Matrix.of_apply, diag, Matrix.diagonal_apply_ne _ h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.diagonal_apply_ne _ hi)

variable [Fintype X] [Fintype Y]

theorem diag_mass (c : X → Y → ℚ) :
    mass (diag c) = Fintype.card {p : X × Y // c p.1 p.2 ≠ 0} := by
  simp only [mass, diag, Matrix.rank_diagonal, ← Fintype.card_sigma]
  exact Fintype.card_congr
    { toFun := fun p => ⟨(p.1, p.2.1), p.2.2⟩
      invFun := fun p => ⟨p.1.1, p.1.2, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem diag_pure {P Q : Type} (c : X → Y → ℚ) :
    Pure (diag c) P Q ↔ CZ.Extract c (Fin 1) P Q := by
  simp only [Pure, diag, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, CZ.Extract, Fin.sum_univ_one]
  constructor
  · rintro ⟨A, A', B, D, h⟩
    exact ⟨fun v x _ => A v x, fun w x _ => A' w x,
      fun p y _ => B p y, fun q y _ => D q y, h⟩
  · rintro ⟨A, A', B, D, h⟩
    exact ⟨fun v x => A v x 0, fun w x => A' w x 0,
      fun p y => B p y 0, fun q y => D q y 0, h⟩

end Gen
