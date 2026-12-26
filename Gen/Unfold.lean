import Gen.Defs
import Gen.Reindex

namespace Gen

/-- Flatten the three nested powers while leaving the first factor unchanged. -/
theorem pure_unfold {X Y Z P Q : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {M : X → Matrix Y Z ℚ} {k n : ℕ}
    (h : Pure (times (powM M k) (powM (powM (powM M n) n) n)) P Q) :
    Pure (times (powM M k) (powM M (n^3))) P Q := by
  rw [show n^3 = (n*n)*n by ring]
  let blocks (m : ℕ) (T : Type) : (Fin (m*n) → T) ≃ (Fin m → Fin n → T) :=
    (finProdFinEquiv.symm.arrowCongr (Equiv.refl T)).trans (Equiv.curry (Fin m) (Fin n) T)
  have flat {A B C : Type} (K : A → Matrix B C ℚ) (m : ℕ)
      (x : Fin (m*n) → A) (y : Fin (m*n) → B) (z : Fin (m*n) → C) :
      powM K (m*n) x y z =
        powM (powM K n) m (blocks m A x) (blocks m B y) (blocks m C z) := by
    let e : Fin m × Fin n ≃ Fin (m*n) := finProdFinEquiv
    let f := fun i => K (x i) (y i) (z i)
    exact (e.prod_comp f).symm.trans (Fintype.prod_prod_type (fun p => f (e p)))
  let inputs (T : Type) := Equiv.prodCongr (Equiv.refl (Fin k → T))
    ((blocks (n*n) T).trans (blocks n (Fin n → T)))
  refine pure_equiv h (inputs X) (inputs Y) (inputs Z) (Equiv.refl P) (Equiv.refl Q) ?_
  intro x y z
  exact congrArg (fun a => powM M k x.1 y.1 z.1 * a)
    ((flat M (n*n) x.2 y.2 z.2).trans (flat (powM M n) n _ _ _))

end Gen
