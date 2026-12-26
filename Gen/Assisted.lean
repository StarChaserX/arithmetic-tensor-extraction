import Gen.Bound
import Gen.Mass

namespace Gen

open Filter Topology

/-- Allowing an auxiliary index of size at most 2^(ηk) changes the rate by at most η. -/
theorem assisted_of_achieve {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {M : X → Matrix Y Z ℚ} (hs : 0 < mass M) (h : Achieve M) :
    Tendsto (fun η => sSup (rates M η)) (𝓝[>] 0) (𝓝 (Real.logb 2 (mass M))) := by
  let L := Real.logb 2 (mass M)
  have hi (η : ℝ) : ∀ r ∈ rates M η, r ≤ L + η := by
    rintro _ ⟨k, J, m, s, hk, _, hm, hs', hJ, he, rfl⟩
    have hb := ex_bound he
    simp only [Fintype.card_fin, mass_pow] at hb
    apply (div_le_iff₀ (show (0 : ℝ) < k by positivity)).2
    unfold L
    rw [Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (by positivity),
      add_mul, add_comm, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      mul_comm (Real.logb 2 _), ← Real.logb_pow,
      Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) (by positivity)]
    calc
      (↑(m * s : ℕ) : ℝ) ≤ (J : ℝ) * (mass M : ℝ)^k := by exact_mod_cast hb
      _ ≤ _ := mul_le_mul_of_nonneg_right hJ (by positivity)
  have bounds (η : ℝ) (hη : 0 < η) :
      L - η ≤ sSup (rates M η) ∧ sSup (rates M η) ≤ L + η := by
    obtain ⟨k, m, s, hk, hm, hs', hp, ha⟩ := h (L - η) (sub_lt_self L hη)
    have hr : Real.logb 2 (↑(m * s : ℕ)) / k ∈ rates M η := by
      refine ⟨k, 1, m, s, hk, Nat.one_pos, hm, hs', ?_, pure_ex hp, rfl⟩
      rw [Nat.cast_one]
      exact Real.one_le_rpow (by norm_num) (by positivity)
    exact ⟨ha.le.trans (le_csSup ⟨L + η, hi η⟩ hr), csSup_le ⟨_, hr⟩ (hi η)⟩
  have hpos : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := self_mem_nhdsWithin
  have hzero : Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlo : Tendsto (fun η : ℝ => L - η) (𝓝[>] 0) (𝓝 L) := by
    simpa only [sub_zero] using hzero.const_sub L
  have hup : Tendsto (fun η : ℝ => L + η) (𝓝[>] 0) (𝓝 L) := by
    simpa only [add_zero] using hzero.const_add L
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup
    (hpos.mono fun η hη => (bounds η hη).1) (hpos.mono fun η hη => (bounds η hη).2)

end Gen
