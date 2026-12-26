import CZ.Defs

noncomputable section
open Classical
namespace Gen

variable {X Y Z : Type}

def mass [Fintype X] [Fintype Y] [Fintype Z] (M : X → Matrix Y Z ℚ) : ℕ := ∑ x, (M x).rank

def Ex [Fintype X] [Fintype Y] [Fintype Z] (M : X → Matrix Y Z ℚ)
    (J P Q : Type) [Fintype J] : Prop :=
  ∃ (A A' : P → X → J → ℚ) (B : Q → Y → J → ℚ) (D : Q → Z → J → ℚ),
    ∀ v w p q, (∑ x, ∑ y, ∑ z, ∑ i, M x y z * A v x i * A' w x i * B p y i * D q z i)
      = if v = w ∧ p = q then 1 else 0

def Pure [Fintype X] [Fintype Y] [Fintype Z] (M : X → Matrix Y Z ℚ)
    (P Q : Type) : Prop :=
  ∃ (A A' : P → X → ℚ) (B : Q → Y → ℚ) (D : Q → Z → ℚ),
    ∀ v w p q, (∑ x, ∑ y, ∑ z, M x y z * A v x * A' w x * B p y * D q z)
      = if v = w ∧ p = q then 1 else 0

def Helper [Fintype X] [Fintype Y] [Fintype Z] (M : X → Matrix Y Z ℚ)
    (I : Type) : Prop :=
  ∃ (A A' : I → X → ℚ) (B : I → Y → ℚ) (D : Z → ℚ),
    ∀ r s t, (∑ x, ∑ y, ∑ z, M x y z * A r x * A' s x * B t y * D z)
      = if r = s ∧ r = t then 1 else 0

def times {U V W : Type} (M : X → Matrix Y Z ℚ) (K : U → Matrix V W ℚ)
    (x : X × U) : Matrix (Y × V) (Z × W) ℚ :=
  Matrix.of fun y z => M x.1 y.1 z.1 * K x.2 y.2 z.2

def flip (M : X → Matrix Y Z ℚ) (x : X) : Matrix Z Y ℚ := (M x).transpose

def powM (M : X → Matrix Y Z ℚ) (n : ℕ) (x : Fin n → X) :
    Matrix (Fin n → Y) (Fin n → Z) ℚ :=
  Matrix.of fun y z => ∏ i, M (x i) (y i) (z i)

def hit [Fintype X] [Fintype Y] [Fintype Z] (M : X → Matrix Y Z ℚ) (k m s : ℕ) : Prop :=
  Pure (powM M k) (Fin m) (Fin s)

def pairs [Fintype X] [Fintype Y] [Fintype Z] (M : X → Matrix Y Z ℚ) (k : ℕ) : Set ℕ :=
  {u | ∃ m s : ℕ, 0 < m ∧ 0 < s ∧ hit M k m s ∧ u = m*s}

def best [Fintype X] [Fintype Y] [Fintype Z] (M : X → Matrix Y Z ℚ) (k : ℕ) : ℕ :=
  sSup (pairs M k)

def rates [Fintype X] [Fintype Y] [Fintype Z] (M : X → Matrix Y Z ℚ) (η : ℝ) : Set ℝ :=
  {r | ∃ k J m s : ℕ, 0 < k ∧ 0 < J ∧ 0 < m ∧ 0 < s ∧
    (J : ℝ) ≤ (2:ℝ) ^ (η * k) ∧ Ex (powM M k) (Fin J) (Fin m) (Fin s) ∧
    r = Real.logb 2 (↑(m*s : ℕ)) / k}

def Achieve [Fintype X] [Fintype Y] [Fintype Z] (M : X → Matrix Y Z ℚ) : Prop :=
  ∀ a : ℝ, a < Real.logb 2 (mass M) → ∃ k m s : ℕ, 0 < k ∧ 0 < m ∧ 0 < s ∧
    hit M k m s ∧ a < Real.logb 2 (↑(m*s : ℕ)) / k

end Gen
