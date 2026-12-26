import CZ.Batch
import CZ.Cards
import CZ.Cost
import CZ.Flatten
import CZ.Repeat
import Gen.Construction
import Gen.CZHelper

namespace Gen

/-- Exact finite conversion for the previous CZ construction. The q extra
copies supply the entire auxiliary register, so the outside index has size 1. -/
theorem cz_pure_finite (n q : ℕ) (hq : CZ.budget n ≤ 2^q) :
    CZ.feasible (n^3+q) 1 (2^(n^3)) (2^(n^3)) := by
  obtain ⟨hj, hp, _⟩ := CZ.cards n
  obtain ⟨ex, ey, hc⟩ := CZ.flatten_block n
  have hstep := CZ.step_move (d := CZ.cz (n^3)) (CZ.step_repeat (CZ.batch n) n)
    ex ey (Equiv.refl _) (Equiv.refl _) hc
  have hg := diag_step hstep
  change Step (diag (CZ.power CZ.sign (n^3))) _ _ _ _ at hg
  rw [← diag_pow] at hg
  have ha := make_helper cz_helper (hj.le.trans hq)
  have h := pure_hit (pure_add (consume ha hg))
  unfold hit at h
  have hc' : Fintype.card (CZ.Bits (n^3)) = 2^(n^3) := by
    simp only [CZ.Bits, Fintype.card_fun, Fintype.card_fin]
  rw [hp, hc', diag_pow, diag_pure] at h
  rw [Nat.add_comm]
  exact h

theorem cz_pure_quadratic (n : ℕ) (hn : 0 < n) :
    CZ.feasible (n^3 + 6*n^2) 1 (2^(n^3)) (2^(n^3)) :=
  cz_pure_finite n (6*n^2) (CZ.cost_bound n hn)

end Gen
