import CZ.Defs
import CZ.Upper
import CZ.Logs

namespace CZ

theorem upper_rate (η : ℝ) (_ : 0 < η) : ∀ r ∈ rates η, r ≤ 2 + η := by
  rintro r ⟨k, J, m, s, hk, _, hm, hs, hJ, h, rfl⟩
  unfold feasible at h
  apply log_upper hk hm hs hJ
  simpa only [Bits, Fintype.card_fun, Fintype.card_fin] using extract_bound h

end CZ
