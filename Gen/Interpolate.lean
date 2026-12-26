import Gen.Steps
import CZ.Vander

namespace Gen

/-- Recover the constant term by placing the interpolation weights on the first leg. -/
theorem interpolate {X Y Z I R P : Type} [Fintype X] [Fintype Y] [Fintype I]
    {M : X → Matrix Y Z ℚ} {d : ℕ} (h : Raw M I R P d) :
    Step M I (Fin (d + 1)) R P := by
  obtain ⟨A, A', B, hraw⟩ := h
  obtain ⟨z, hz, a, ha⟩ := CZ.moments d
  refine ⟨fun r v x ij => a 0 ij.2 * A (z ij.2) r v x ij.1,
    fun s w x ij => A' (z ij.2) s w x ij.1,
    fun t p y ij => B (z ij.2) t p y ij.1, ?_⟩
  intro r s t v w p q
  obtain ⟨u, e, he, hu, heval⟩ := hraw r s t v w p q
  calc
    _ = ∑ j, a 0 j * form M (A (z j)) (A' (z j)) (B (z j)) r s t v w p q := by
      simp only [form, Fintype.sum_prod_type_right, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun i _ => ?_
      ring
    _ = u * ∑ j, a 0 j * z j ^ e := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [heval (z j) (hz j)]
      ring
    _ = CZ.target r s t (v, p) (w, q) := by
      rw [ha 0 e (Nat.zero_le d) he, ← hu]
      cases e <;> simp

/-- A step is invariant under reindexing its auxiliary product. -/
theorem step_aux {X Y Z H F R P H' F' : Type} [Fintype X] [Fintype Y]
    [Fintype H] [Fintype F] [Fintype H'] [Fintype F'] {M : X → Matrix Y Z ℚ}
    (h : Step M H F R P) (e : H' × F' ≃ H × F) : Step M H' F' R P := by
  obtain ⟨A, A', B, heq⟩ := h
  refine ⟨fun r v x i => A r v x (e i), fun s w x i => A' s w x (e i),
    fun t p y i => B t p y (e i), ?_⟩
  intro r s t v w p q
  rw [← heq r s t v w p q]
  unfold form
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  exact Fintype.sum_equiv e _ _ fun _ => rfl

end Gen
