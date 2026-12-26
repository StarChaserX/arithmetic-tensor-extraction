import Mathlib

noncomputable section
open Classical
namespace CZ

abbrev Bits (k : ℕ) := Fin k → Fin 2
def sign (x y : Fin 2) : ℚ := if x = 0 ∧ y = 0 then -1 else 1
def power {X Y : Type} (c : X → Y → ℚ) (n : ℕ) (x : Fin n → X) (y : Fin n → Y) : ℚ :=
  ∏ i, c (x i) (y i)
def cz (k : ℕ) : Bits k → Bits k → ℚ := power sign k

def target {P R : Type} (r s t : R) (v w : P) : ℚ :=
  if r = s ∧ r = t ∧ v = w then 1 else 0

def form {X Y I P R : Type} [Fintype X] [Fintype I] (c : X → Y → ℚ)
    (A A' : R → P → X → I → ℚ) (B : R → Y → I → ℚ)
    (r s t : R) (v w : P) (y : Y) : ℚ :=
  ∑ x, ∑ i, c x y * A r v x i * A' s w x i * B t y i

def Step {X Y : Type} [Fintype X] (c : X → Y → ℚ)
    (H F R P : Type) [Fintype H] [Fintype F] : Prop :=
  ∃ (A A' : R → P → X → H × F → ℚ) (B : R → Y → H × F → ℚ),
    ∀ r s t v w y, form c A A' B r s t v w y = target r s t v w

def Raw {X Y : Type} [Fintype X] (c : X → Y → ℚ)
    (I R P : Type) [Fintype I] (d : ℕ) : Prop :=
  ∃ (A A' : ℚ → R → P → X → I → ℚ) (B : ℚ → R → Y → I → ℚ),
    ∀ (r s t : R) (v w : P) (y : Y), ∃ (u : ℚ) (e : ℕ), e ≤ d ∧
      u * (0 : ℚ)^e = target r s t v w ∧
      ∀ z : ℚ, z ≠ 0 → form c (A z) (A' z) (B z) r s t v w y = u * z^e

def Extract {X Y : Type} [Fintype X] [Fintype Y] (c : X → Y → ℚ)
    (J P Q : Type) [Fintype J] : Prop :=
  ∃ (A A' : P → X → J → ℚ) (B B' : Q → Y → J → ℚ),
    ∀ v w p q, (∑ x, ∑ y, ∑ i, c x y * A v x i * A' w x i * B p y i * B' q y i)
      = if v = w ∧ p = q then 1 else 0

def feasible (k J m s : ℕ) : Prop :=
  Extract (cz k) (Fin J) (Fin m) (Fin s)

def rates (η : ℝ) : Set ℝ :=
  {r | ∃ k J m s : ℕ, 0 < k ∧ 0 < J ∧ 0 < m ∧ 0 < s ∧
    (J : ℝ) ≤ (2:ℝ) ^ (η * k) ∧ feasible k J m s ∧
    r = Real.logb 2 (↑(m*s : ℕ)) / k}

end CZ
