import Gen.Steps
import Gen.Compose
import Gen.Move

namespace Gen

theorem step_empty {X Y Z : Type} [Fintype X] [Fintype Y] (M : X → Matrix Y Z ℚ)
    (H F P : Type) [Fintype H] [Fintype F] :
    Step (powM M 0) H (Fin 0 → F) H (Fin 0 → P) := by
  classical
  let δ (r : H) (i : H × (Fin 0 → F)) : ℚ := if i.1 = r then 1 else 0
  refine ⟨fun r _ _ => δ r, fun s _ _ => δ s, fun t _ _ => δ t, ?_⟩
  intro r s t v w p q
  rw [form, Fintype.sum_unique, Fintype.sum_unique,
    Finset.sum_eq_single_of_mem (r, default) (Finset.mem_univ _)]
  · simp [δ, powM, CZ.target, Subsingleton.elim v w, Subsingleton.elim p q, ← ite_and, and_comm]
  · intro i _ hi
    have h : i.1 ≠ r := fun e => hi (Prod.ext e (Subsingleton.elim _ _))
    simp [δ, h]

/-- Each repetition preserves the shared index and adds one fresh index and output. -/
theorem step_repeat {X Y Z H F P : Type} [Fintype X] [Fintype Y] [Fintype H] [Fintype F]
    {M : X → Matrix Y Z ℚ} (h : Step M H F H P) (n : ℕ) :
    Step (powM M n) H (Fin n → F) H (Fin n → P) := by
  induction n with
  | zero => exact step_empty M H F P
  | succ n ih =>
    refine step_move (step_comp h ih)
      (Fin.consEquiv (fun _ : Fin (n + 1) => X)).symm
      (Fin.consEquiv (fun _ : Fin (n + 1) => Y)).symm
      (Fin.consEquiv (fun _ : Fin (n + 1) => Z)).symm
      (Fin.consEquiv (fun _ : Fin (n + 1) => F)).symm
      (Fin.consEquiv (fun _ : Fin (n + 1) => P)).symm ?_
    intro x y z
    exact Fin.prod_univ_succ (fun i => M (x i) (y i) (z i))

end Gen
