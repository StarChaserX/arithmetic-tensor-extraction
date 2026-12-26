import CZ.Defs

noncomputable section
open Classical
namespace CZ

variable {X Y J P Q : Type}

/-- Entries of the four-leg source tensor in the product bases. -/
def denseEntry (c : X → Y → ℚ) (x x' : X) (y y' : Y) (i i' j j' : J) : ℚ :=
  if i = j' ∧ i = j ∧ i = i' ∧ y = y' ∧ x = x' then c x y else 0

variable [Fintype X] [Fintype Y] [Fintype J]

/-- Four independent maps, summing over every input coordinate of each leg. -/
def DenseRestriction (c : X → Y → ℚ) (J P Q : Type) [Fintype J] : Prop :=
  ∃ (A A' : P → X → J → ℚ) (B B' : Q → Y → J → ℚ),
    ∀ v w p q,
      (∑ x, ∑ y, ∑ i, ∑ x', ∑ y', ∑ i', ∑ j, ∑ j',
        denseEntry c x x' y y' i i' j j' * A v x i * A' w x' i' * B p y j * B' q y' j')
        = if v = w ∧ p = q then 1 else 0

/-- Collapsing the five equality indicators preserves the four witnesses. -/
theorem extract_iff_dense (c : X → Y → ℚ) :
    Extract c J P Q ↔ DenseRestriction c J P Q := by
  simp only [DenseRestriction, denseEntry, ite_and, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Extract]

end CZ
