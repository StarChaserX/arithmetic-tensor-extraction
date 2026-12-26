import CZ.Defs
import CZ.Fold
import CZ.Block

namespace CZ

/-- Group the coordinates into an array of blocks and encode each left block as an index. -/
theorem flatten_block (n : ℕ) :
    ∃ (ex : Bits (n^3) ≃ (Fin n → Fin n → Fin (2^n)))
      (ey : Bits (n^3) ≃ (Fin n → Fin n → Bits n)),
      ∀ x y, cz (n^3) x y = power (power (block n) n) n (ex x) (ey y) := by
  rw [show n^3 = n * (n*n) by ring]
  obtain ⟨ax, ay, ha⟩ := power_flat sign n (n*n)
  obtain ⟨cx, cy, hc⟩ := power_flat (power sign n) n n
  let encode := Equiv.arrowCongr (Equiv.refl (Fin n))
    (Equiv.arrowCongr (Equiv.refl (Fin n)) (bitEquiv n).symm)
  refine ⟨(ax.trans cx).trans encode, ay.trans cy, ?_⟩
  intro x y
  refine (ha x y).trans ((hc (ax x) (ay y)).trans ?_)
  simp [power, block, cz, encode, Equiv.arrowCongr_apply]

end CZ
