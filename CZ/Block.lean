import CZ.Defs

noncomputable section
namespace CZ

def bitEquiv (n : ℕ) : Fin (2^n) ≃ Bits n :=
  Fintype.equivOfCardEq (by simp only [Bits, Fintype.card_fun, Fintype.card_fin])

def block (n : ℕ) (x : Fin (2^n)) (y : Bits n) : ℚ :=
  cz n (bitEquiv n x) y

theorem block_ne (n : ℕ) (x : Fin (2^n)) (y : Bits n) : block n x y ≠ 0 := by
  unfold block cz power
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  unfold sign
  split <;> simp

end CZ
