import CZ.Defs
import CZ.Compose
import CZ.Move
import CZ.Empty

namespace CZ

/-- Repeating a step preserves the shared index and accumulates a tuple of fresh indices. -/
theorem step_repeat {X Y H F P : Type} [Fintype X] [Fintype H] [Fintype F]
    {c : X → Y → ℚ} (h : Step c H F H P) (n : ℕ) :
    Step (power c n) H (Fin n → F) H (Fin n → P) := by
  induction n with
  | zero => exact step_empty c H F P
  | succ n ih =>
    refine step_move (step_comp h ih)
      (Fin.consEquiv (fun _ : Fin (n + 1) => X)).symm
      (Fin.consEquiv (fun _ : Fin (n + 1) => Y)).symm
      (Fin.consEquiv (fun _ : Fin (n + 1) => F)).symm
      (Fin.consEquiv (fun _ : Fin (n + 1) => P)).symm ?_
    intro x y
    exact Fin.prod_univ_succ (fun i => c (x i) (y i))

end CZ
