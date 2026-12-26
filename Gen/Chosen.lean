import Gen.Mass
import Gen.Select
import Gen.Common
import Gen.Lift

namespace Gen

/-- Select distinct slices of the tensor power and compress their columns
uniformly so that each selected matrix has a left inverse. -/
theorem chosen {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (M : X → Matrix Y Z ℚ) (hs : 0 < mass M) (n : ℕ) :
    ∃ N d : ℕ, ∃ (K : Fin N → Matrix (Fin n → Y) (Fin d) ℚ)
      (W : Fin N → Matrix (Fin d) (Fin n → Y) ℚ),
      0 < N ∧ 0 < d ∧ N ≤ (Fintype.card X)^n ∧
      (mass M)^n ≤ (2 * (Fintype.card Y * n + 1)) * (N * d) ∧
      Sub (powM M n) K ∧ (∀ x, W x * K x = 1) := by
  have hb (x : Fin n → X) : (powM M n x).rank ≤ 2 ^ (Fintype.card Y * n) := by
    refine (powM M n x).rank_le_card_height.trans ?_
    rw [Fintype.card_fun, Fintype.card_fin, pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) n
  have hp : 0 < mass (powM M n) := by
    rw [mass_pow]
    exact pow_pos hs n
  obtain ⟨N, d, f, hN, hd, hr, hm⟩ :=
    select_rank (fun x => (powM M n x).rank) (Fintype.card Y * n) hb hp
  obtain ⟨V, W, hw⟩ := common_right (fun i => powM M n (f i)) d hr
  refine ⟨N, d, fun i => powM M n (f i) * V, W, hN, hd, ?_, ?_, ⟨f, V, fun _ => rfl⟩, ?_⟩
  · simpa only [Fintype.card_fun, Fintype.card_fin] using Fintype.card_le_of_embedding f
  · rw [← mass_pow]
    exact hm
  · intro i
    rw [← Matrix.mul_assoc]
    exact hw i

end Gen
