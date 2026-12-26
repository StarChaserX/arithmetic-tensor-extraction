import CZ.Defs
import CZ.FormPower
import CZ.TargetPower

namespace CZ

/-- In parallel copies the coefficients multiply and the exponents add. -/
theorem raw_parallel {X Y I R P : Type} [Fintype X] [Fintype I]
    {c : X → Y → ℚ} {d : ℕ} (h : Raw c I R P d) (n : ℕ) :
    Raw (power c n) (Fin n → I) (Fin n → R) (Fin n → P) (n * d) := by
  classical
  obtain ⟨A, A', B, hform⟩ := h
  refine ⟨fun z r v x i => ∏ j, A z (r j) (v j) (x j) (i j),
    fun z s w x i => ∏ j, A' z (s j) (w j) (x j) (i j),
    fun z t y i => ∏ j, B z (t j) (y j) (i j), ?_⟩
  intro r s t v w y
  choose u e hdegree hzero hnonzero using
    fun j : Fin n => hform (r j) (s j) (t j) (v j) (w j) (y j)
  refine ⟨∏ j, u j, ∑ j, e j, ?_, ?_, ?_⟩
  · calc
      ∑ j, e j ≤ ∑ _ : Fin n, d := Finset.sum_le_sum fun j _ => hdegree j
      _ = n * d := by simp
  · rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, ← target_power r s t v w]
    exact Finset.prod_congr rfl fun j _ => hzero j
  · intro z hz
    rw [form_power c (A z) (A' z) (B z) n r s t v w y,
      ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => hnonzero j z hz

end CZ
