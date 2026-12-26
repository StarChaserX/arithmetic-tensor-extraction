import CZ.Defs

namespace CZ

theorem step_empty {X Y : Type} [Fintype X] (c : X → Y → ℚ) (H F P : Type)
    [Fintype H] [Fintype F] : Step (power c 0) H (Fin 0 → F) H (Fin 0 → P) := by
  classical
  let δ (r : H) (i : H × (Fin 0 → F)) : ℚ := if i.1 = r then 1 else 0
  refine ⟨fun r _ _ => δ r, fun s _ _ => δ s, fun t _ => δ t, ?_⟩
  intro r s t v w y
  rw [form, Fintype.sum_unique, Finset.sum_eq_single_of_mem (r, default) (Finset.mem_univ _)]
  · simp [δ, power, target, Subsingleton.elim v w, ← ite_and, and_comm]
  · intro i _ hi
    have h : i.1 ≠ r := fun e => hi (Prod.ext e (Subsingleton.elim _ _))
    simp [δ, h]

end CZ
