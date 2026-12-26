import CZ.Defs

namespace CZ

/-- Fix one common label and use the identity on the fourth factor. -/
theorem finish_step {X Y H F R P : Type} [Fintype X] [Fintype Y]
    [Fintype H] [Fintype F] [Nonempty R] {c : X → Y → ℚ}
    (h : Step c H F R P) : Extract c (H × F) P Y := by
  classical
  obtain ⟨r⟩ := ‹Nonempty R›
  obtain ⟨A, A', B, hform⟩ := h
  refine ⟨A r, A' r, (fun p y i => if p = y then B r y i else 0),
    (fun q y _ => if q = y then 1 else 0), ?_⟩
  intro v w p q
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem q (Finset.mem_univ _)]
  · by_cases hpq : p = q
    · simpa [hpq, form, target] using hform r r r v w q
    · simp [hpq]
  · intro y _ hy
    simp [Ne.symm hy]

end CZ
