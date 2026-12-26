import Gen.Single
import Gen.Parallel
import Gen.Interpolate

namespace Gen

/-- Share one interpolation index across all copies and split each moment
index into a reusable label and a fresh bit. -/
theorem batch {N d : ℕ} {Y : Type} [Fintype Y]
    (M : Fin N → Matrix Y (Fin d) ℚ) (W : Fin N → Matrix (Fin d) Y ℚ)
    (h : ∀ x, W x * M x = 1) (n : ℕ) (hN : 0 < N) :
    Step (powM M n) (Labels N n) (Fresh N n) (Labels N n) (Labels N n) := by
  have hstep := interpolate (raw_parallel (raw_single M W h) n)
  refine step_aux hstep (Fintype.equivOfCardEq ?_)
  have hsize : 1 ≤ 2 * N := by omega
  simp only [Labels, Fresh, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Nat.sub_add_cancel hsize, mul_pow]
  ac_rfl

end Gen
