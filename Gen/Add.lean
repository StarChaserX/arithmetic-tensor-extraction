import Gen.Defs
import Gen.Reindex
import Gen.PureTimes

namespace Gen

/-- Split each input string into its first `k` and last `l` coordinates. -/
theorem pure_add {X Y Z P Q : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {M : X → Matrix Y Z ℚ} {k l : ℕ}
    (h : Pure (times (powM M k) (powM M l)) P Q) : Pure (powM M (k + l)) P Q := by
  let e (T : Type) : (Fin (k + l) → T) ≃ (Fin k → T) × (Fin l → T) :=
    (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl T)).trans
      (Equiv.sumArrowEquivProdArrow (Fin k) (Fin l) T)
  refine pure_equiv h (e X) (e Y) (e Z) (Equiv.refl P) (Equiv.refl Q) ?_
  intro x y z
  exact Fin.prod_univ_add (a := k) (b := l) (fun i => M (x i) (y i) (z i))

/-- Concatenating two extractions multiplies their two output sizes. -/
theorem hit_add {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {M : X → Matrix Y Z ℚ} {k l m s u v : ℕ}
    (h : hit M k m s) (g : hit M l u v) : hit M (k + l) (m * u) (s * v) := by
  unfold hit at *
  exact pure_equiv (pure_add (pure_times h g)) (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
    finProdFinEquiv.symm finProdFinEquiv.symm (fun _ _ _ => rfl)

end Gen
