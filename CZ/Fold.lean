import CZ.Defs

namespace CZ

theorem power_flat {X Y : Type} (c : X → Y → ℚ) (n m : ℕ) :
    ∃ (ex : (Fin (n*m) → X) ≃ (Fin m → Fin n → X))
      (ey : (Fin (n*m) → Y) ≃ (Fin m → Fin n → Y)),
      ∀ x y, power c (n*m) x y = power (power c n) m (ex x) (ey y) := by
  let e : Fin m × Fin n ≃ Fin (n*m) :=
    (Equiv.prodComm (Fin m) (Fin n)).trans finProdFinEquiv
  let blocks (Z : Type) := (e.symm.arrowCongr (Equiv.refl Z)).trans
    (Equiv.curry (Fin m) (Fin n) Z)
  refine ⟨blocks X, blocks Y, ?_⟩
  intro x y
  let f := fun i => c (x i) (y i)
  exact (e.prod_comp f).symm.trans (Fintype.prod_prod_type (fun p => f (e p)))

end CZ
