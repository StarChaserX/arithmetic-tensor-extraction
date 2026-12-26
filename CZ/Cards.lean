import CZ.Defs

namespace CZ

abbrev Labels (n : ℕ) := Fin n → Fin (2 ^ n)
abbrev Fresh (n : ℕ) := (Fin n → Fin 2) × Fin (n * (2 ^ n) ^ 2 + 1)

def budget (n : ℕ) : ℕ :=
  (2 ^ n) ^ n * (2 ^ n * (n * (2 ^ n) ^ 2 + 1)) ^ n

theorem aux_equiv (n : ℕ) :
    Nonempty (Labels n × Fresh n ≃
      (Fin n → Fin (2 * (2 ^ n) - 1 + 1)) × Fin (n * (2 ^ n) ^ 2 + 1)) := by
  have h : 1 ≤ 2 * 2 ^ n := Nat.succ_le_of_lt (by positivity)
  refine ⟨Fintype.equivOfCardEq ?_⟩
  simp only [Labels, Fresh, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Nat.sub_add_cancel h, mul_pow]
  ac_rfl

theorem cards (n : ℕ) :
    Fintype.card (Labels n × (Fin n → Fresh n)) = budget n ∧
    Fintype.card (Fin n → Labels n) = 2 ^ (n ^ 3) ∧
    Fintype.card (Fin n → Fin n → Bits n) = 2 ^ (n ^ 3) := by
  have h : ((2 ^ n : ℕ) ^ n) ^ n = 2 ^ (n ^ 3) := by
    rw [← pow_mul, ← pow_mul]
    congr 1
    ring
  simp only [Labels, Fresh, Bits, budget, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  exact ⟨by trivial, h, h⟩

end CZ
