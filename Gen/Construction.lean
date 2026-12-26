import Gen.Add
import Gen.Batch
import Gen.Consume
import Gen.HelperPow
import Gen.Lift
import Gen.Overhead
import Gen.Repeat
import Gen.Sub
import Gen.Unfold

namespace Gen

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

/-- Manufacture the entire auxiliary register from copies of the source.
Only the first three legs have a label, and each label is used linearly. -/
theorem make_helper {M : X → Matrix Y Z ℚ} (h : Helper M (Fin 2))
    {I : Type} [Fintype I] {k : ℕ} (hI : Fintype.card I ≤ 2^k) :
    Helper (powM M k) I := by
  have hc : Fintype.card I ≤ Fintype.card (Fin k → Fin 2) := by
    simpa only [Fintype.card_fun, Fintype.card_fin] using hI
  exact helper_embed (helper_pow h k) (Classical.choice
    (Function.Embedding.nonempty_of_card_le hc))

/-- The actual finite restriction, before replacing the two output alphabets by Fin. -/
theorem pure_batch {M : X → Matrix Y Z ℚ} (h : Helper M (Fin 2))
    {n N d : ℕ} (hn : 0 < n) (hN : 0 < N) (hcard : N ≤ (Fintype.card X)^n)
    (K : Fin N → Matrix (Fin n → Y) (Fin d) ℚ)
    (W : Fin N → Matrix (Fin d) (Fin n → Y) ℚ)
    (hs : Sub (powM M n) K) (hw : ∀ x, W x * K x = 1) :
    Pure (powM M ((3*Fintype.card X+3)*n^2+n^3))
      (Fin n → Labels N n) (Fin n → Fin n → Fin d) := by
  letI : NeZero N := ⟨hN.ne'⟩
  have aux := make_helper h (overhead hn hcard)
  have blocks := step_repeat (batch K W hw n hN) n
  have converted := consume aux blocks
  obtain ⟨f, D, hD⟩ := sub_left (powM M ((3*Fintype.card X+3)*n^2))
    (sub_pow (sub_pow hs n) n)
  exact pure_add (pure_unfold (pure_sub f D hD converted))

theorem pure_hit {M : X → Matrix Y Z ℚ} {k : ℕ} {P Q : Type}
    [Fintype P] [Fintype Q] (h : Pure (powM M k) P Q) :
    hit M k (Fintype.card P) (Fintype.card Q) := by
  unfold hit
  exact pure_equiv h (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
    (Fintype.equivFin P).symm (Fintype.equivFin Q).symm (fun _ _ _ => rfl)

end Gen
