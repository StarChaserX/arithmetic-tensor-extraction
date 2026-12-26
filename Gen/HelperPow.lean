import Gen.Defs

namespace Gen

/-- Coordinatewise products of the four witnesses extract a whole string of labels. -/
theorem helper_pow {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {M : X → Matrix Y Z ℚ} (h : Helper M I) (n : ℕ) :
    Helper (powM M n) (Fin n → I) := by
  classical
  obtain ⟨A, A', B, D, hA⟩ := h
  refine ⟨fun r x => ∏ i, A (r i) (x i),
    fun s x => ∏ i, A' (s i) (x i),
    fun t y => ∏ i, B (t i) (y i),
    fun z => ∏ i, D (z i), ?_⟩
  intro r s t
  simpa only [powM, Matrix.of_apply, Fintype.prod_sum, Finset.prod_mul_distrib,
    Fintype.prod_boole, forall_and, funext_iff] using
    congrArg (fun f : Fin n → ℚ => ∏ i, f i) (funext fun i => hA (r i) (s i) (t i))

/-- Restricting the three labelled witnesses to an embedded family preserves equality. -/
theorem helper_embed {X Y Z I J : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {M : X → Matrix Y Z ℚ} (h : Helper M I) (e : J ↪ I) : Helper M J := by
  classical
  obtain ⟨A, A', B, D, hA⟩ := h
  refine ⟨fun r => A (e r), fun s => A' (e s), fun t => B (e t), D, ?_⟩
  intro r s t
  simpa only [e.injective.eq_iff] using hA (e r) (e s) (e t)

end Gen
