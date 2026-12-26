import CZ.Defs
import CZ.Vander

namespace CZ

/-- Evaluate at nonzero nodes and recover the constant term by weighting the first factor. -/
theorem interpolate {X Y I R P : Type} [Fintype X] [Fintype I]
    {c : X → Y → ℚ} {d : ℕ} (h : Raw c I R P d) :
    Step c I (Fin (d + 1)) R P := by
  obtain ⟨A, A', B, hraw⟩ := h
  obtain ⟨z, hz, a, ha⟩ := moments d
  refine ⟨fun r v x ij => a 0 ij.2 * A (z ij.2) r v x ij.1,
    fun s w x ij => A' (z ij.2) s w x ij.1,
    fun t y ij => B (z ij.2) t y ij.1, ?_⟩
  intro r s t v w y
  obtain ⟨u, e, he, hu, heval⟩ := hraw r s t v w y
  calc
    _ = ∑ j, a 0 j * form c (A (z j)) (A' (z j)) (B (z j)) r s t v w y := by
      simp only [form, Fintype.sum_prod_type_right, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun i _ => ?_
      ring
    _ = u * ∑ j, a 0 j * z j ^ e := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [heval (z j) (hz j)]
      ring
    _ = target r s t v w := by
      rw [ha 0 e (Nat.zero_le d) he, ← hu]
      cases e <;> simp

end CZ
