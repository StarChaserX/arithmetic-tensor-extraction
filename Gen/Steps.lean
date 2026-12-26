import Gen.Defs
noncomputable section
open Classical
namespace Gen
variable {X Y Z I P R : Type} [Fintype X] [Fintype Y]

def form [Fintype I] (M : X → Matrix Y Z ℚ)
    (A A' : R → P → X → I → ℚ) (B : R → Z → Y → I → ℚ)
    (r s t : R) (v w : P) (p q : Z) : ℚ :=
  ∑ x, ∑ y, ∑ i, M x y q * A r v x i * A' s w x i * B t p y i

def Step (M : X → Matrix Y Z ℚ)
    (H F R P : Type) [Fintype H] [Fintype F] : Prop :=
  ∃ (A A' : R → P → X → H × F → ℚ) (B : R → Z → Y → H × F → ℚ),
    ∀ r s t v w p q, form M A A' B r s t v w p q = CZ.target r s t (v,p) (w,q)

def Raw (M : X → Matrix Y Z ℚ)
    (I R P : Type) [Fintype I] (d : ℕ) : Prop :=
  ∃ (A A' : ℚ → R → P → X → I → ℚ) (B : ℚ → R → Z → Y → I → ℚ),
    ∀ (r s t : R) (v w : P) (p q : Z), ∃ (u : ℚ) (e : ℕ), e ≤ d ∧
      u * (0 : ℚ)^e = CZ.target r s t (v,p) (w,q) ∧
      ∀ z : ℚ, z ≠ 0 → form M (A z) (A' z) (B z) r s t v w p q = u * z^e

abbrev Labels (N n : ℕ) := Fin n → Fin N
abbrev Fresh (N n : ℕ) := (Fin n → Fin 2) × Fin (n*N^2+1)
abbrev Aux (N n : ℕ) := Labels N n × (Fin n → Fresh N n)
end Gen
