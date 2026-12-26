import Gen.Steps

namespace Gen

/-- The target on two pairs of functions factors coordinatewise. -/
theorem target_power {P R Z : Type} {n : ℕ} (r s t : Fin n → R) (v w : Fin n → P)
    (p q : Fin n → Z) :
    (∏ j, CZ.target (r j) (s j) (t j) (v j, p j) (w j, q j)) =
      CZ.target r s t (v, p) (w, q) := by
  classical
  simp only [CZ.target, Prod.mk.injEq, Fintype.prod_boole, forall_and, funext_iff]

/-- Taking a tensor power factors the form into its coordinate forms. -/
theorem form_power {X Y Z I P R : Type} [Fintype X] [Fintype Y] [Fintype I]
    (M : X → Matrix Y Z ℚ) (A A' : R → P → X → I → ℚ) (B : R → Z → Y → I → ℚ) (n : ℕ)
    (r s t : Fin n → R) (v w : Fin n → P) (p q : Fin n → Z) :
    form (powM M n)
      (fun (a : Fin n → R) (b : Fin n → P) (x : Fin n → X) (i : Fin n → I) =>
        ∏ j, A (a j) (b j) (x j) (i j))
      (fun (a : Fin n → R) (b : Fin n → P) (x : Fin n → X) (i : Fin n → I) =>
        ∏ j, A' (a j) (b j) (x j) (i j))
      (fun (a : Fin n → R) (b : Fin n → Z) (y : Fin n → Y) (i : Fin n → I) =>
        ∏ j, B (a j) (b j) (y j) (i j)) r s t v w p q =
    ∏ j, form M A A' B (r j) (s j) (t j) (v j) (w j) (p j) (q j) := by
  simp only [form, powM, Matrix.of_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

/-- In parallel copies the coefficients multiply and the exponents add. -/
theorem raw_parallel {X Y Z I R P : Type} [Fintype X] [Fintype Y] [Fintype I]
    {M : X → Matrix Y Z ℚ} {d : ℕ} (h : Raw M I R P d) (n : ℕ) :
    Raw (powM M n) (Fin n → I) (Fin n → R) (Fin n → P) (n * d) := by
  classical
  obtain ⟨A, A', B, hform⟩ := h
  refine ⟨fun z r v x i => ∏ j, A z (r j) (v j) (x j) (i j),
    fun z s w x i => ∏ j, A' z (s j) (w j) (x j) (i j),
    fun z t p y i => ∏ j, B z (t j) (p j) (y j) (i j), ?_⟩
  intro r s t v w p q
  choose u e hdegree hzero hnonzero using
    fun j : Fin n => hform (r j) (s j) (t j) (v j) (w j) (p j) (q j)
  refine ⟨∏ j, u j, ∑ j, e j, ?_, ?_, ?_⟩
  · calc
      ∑ j, e j ≤ ∑ _ : Fin n, d := Finset.sum_le_sum fun j _ => hdegree j
      _ = n * d := by simp
  · rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, ← target_power r s t v w p q]
    exact Finset.prod_congr rfl fun j _ => hzero j
  · intro z hz
    rw [form_power M (A z) (A' z) (B z) n r s t v w p q,
      ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => hnonzero j z hz

end Gen
