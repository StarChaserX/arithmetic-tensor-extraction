import CZ.Defs

namespace CZ

theorem target_power {P R : Type} {n : ℕ} (r s t : Fin n → R) (v w : Fin n → P) :
    (∏ j, target (r j) (s j) (t j) (v j) (w j)) = target r s t v w := by
  classical
  simp only [target, Fintype.prod_boole, forall_and, funext_iff]

end CZ
