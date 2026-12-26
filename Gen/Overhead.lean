import Gen.Steps

namespace Gen

theorem overhead {N n A : ℕ} (hn : 0 < n) (hN : N ≤ A^n) :
    Fintype.card (Aux N n) ≤ 2^((3*A+3)*n^2) := by
  simp only [Aux, Labels, Fresh, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  have h : n + 1 ≤ 2^n := Nat.lt_two_pow_self
  have hN' : N ≤ (2^n)^A := by
    rw [← pow_mul, Nat.mul_comm n A, pow_mul]
    exact hN.trans (Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) n)
  have hsq : 1 ≤ ((2^n)^A)^2 := Nat.pow_pos (Nat.pow_pos (Nat.le_trans hn (Nat.le_of_lt h)))
  have inner : n*N^2 + 1 ≤ 2^n * ((2^n)^A)^2 := by
    calc
      _ ≤ n * ((2^n)^A)^2 + ((2^n)^A)^2 :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN' 2)) hsq
      _ = (n+1) * ((2^n)^A)^2 := (Nat.succ_mul _ _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ h
  calc
    _ ≤ ((2^n)^A)^n * (2^n * (2^n * ((2^n)^A)^2))^n :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hN' n)
        (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ inner) n)
    _ = 2^((3*A+2)*n^2) := by
      simp only [← Nat.pow_mul, ← Nat.pow_add]
      congr 1
      ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.le_succ _))

theorem out_cards (N d n : ℕ) :
    Fintype.card (Fin n → Labels N n) * Fintype.card (Fin n → Fin n → Fin d) =
      (N*d)^(n^2) := by
  simp only [Labels, Fintype.card_fun, Fintype.card_fin, Nat.pow_two, pow_mul, mul_pow]

end Gen
