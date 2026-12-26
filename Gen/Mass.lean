import Gen.Defs
import Gen.RankPow

namespace Gen

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

theorem mass_pow (M : X → Matrix Y Z ℚ) (n : ℕ) :
    mass (powM M n) = (mass M) ^ n := by
  have hp : powM M n = mpow M n := rfl
  simp only [hp, mass, mpow_rank]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (Fintype.prod_sum (fun (_ : Fin n) (x : X) => (M x).rank)).symm

theorem mass_flip (M : X → Matrix Y Z ℚ) : mass (flip M) = mass M := by
  simp only [mass, flip, Matrix.rank_transpose]

theorem mass_pos (M : X → Matrix Y Z ℚ) (h : M ≠ 0) : 0 < mass M := by
  refine Nat.pos_of_ne_zero (fun hm => h ?_)
  funext x
  have hz : (M x).rank = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hm x (Finset.mem_univ x)
  have hf := factor (M x)
  rw [hz] at hf
  obtain ⟨L, R, he⟩ := hf
  change M x = 0
  rw [he]
  ext
  simp [Matrix.mul_apply]

end Gen
