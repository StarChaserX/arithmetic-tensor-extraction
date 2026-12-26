import CZ.Defs

namespace CZ

/-- Taking a tensor power factors the form into its coordinate forms. -/
theorem form_power {X Y I P R : Type} [Fintype X] [Fintype I] (c : X → Y → ℚ)
    (A A' : R → P → X → I → ℚ) (B : R → Y → I → ℚ) (n : ℕ)
    (r s t : Fin n → R) (v w : Fin n → P) (y : Fin n → Y) :
    form (power c n)
      (fun (a : Fin n → R) (b : Fin n → P) (x : Fin n → X) (i : Fin n → I) =>
        ∏ j, A (a j) (b j) (x j) (i j))
      (fun (a : Fin n → R) (b : Fin n → P) (x : Fin n → X) (i : Fin n → I) =>
        ∏ j, A' (a j) (b j) (x j) (i j))
      (fun (a : Fin n → R) (b : Fin n → Y) (i : Fin n → I) =>
        ∏ j, B (a j) (b j) (i j)) r s t v w y =
    ∏ j, form c A A' B (r j) (s j) (t j) (v j) (w j) (y j) := by
  simp only [form, power, Fintype.prod_sum, Finset.prod_mul_distrib]

end CZ
