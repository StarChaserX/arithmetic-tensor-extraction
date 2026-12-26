import Mathlib

open Filter Topology

namespace CZ

/-- The attainable rate 2 and the upper bound 2 + η squeeze the supremum as η ↓ 0. -/
theorem rate_limit (S : ℝ → Set ℝ)
    (lo : ∀ η : ℝ, 0 < η → (2 : ℝ) ∈ S η)
    (hi : ∀ η : ℝ, 0 < η → ∀ r ∈ S η, r ≤ 2 + η) :
    Tendsto (fun η => sSup (S η)) (𝓝[>] 0) (𝓝 2) := by
  have hpos : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := self_mem_nhdsWithin
  have hzero : Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hupper : Tendsto (fun η : ℝ => 2 + η) (𝓝[>] 0) (𝓝 2) := by
    simpa only [add_zero] using hzero.const_add (2 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · exact hpos.mono fun η hη => le_csSup ⟨2 + η, hi η hη⟩ (lo η hη)
  · exact hpos.mono fun η hη => csSup_le ⟨2, lo η hη⟩ (hi η hη)

end CZ
