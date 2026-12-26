import Mathlib

namespace Gen

open Filter Topology

/-- The linear loss in dimension and quadratic overhead in copies disappear at scale. -/
theorem large_scale (S B C : ℕ) (hS : 0 < S) (a : ℝ) (ha : a < Real.logb 2 S) :
    ∃ n : ℕ, 0 < n ∧ ∀ D : ℕ, 0 < D → S^n ≤ (2*(B*n+1))*D →
      a < Real.logb 2 (↑(D^(n^2) : ℕ)) / (↑(C*n^2+n^3 : ℕ)) := by
  let K : ℝ := 2 * (B + 1 : ℝ)
  have hK : 0 < K := by unfold K; positivity
  have hlog : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hbase : Tendsto (fun n : ℕ => Real.logb 2 n / n) atTop (𝓝 0) := by
    simp only [Real.logb, div_right_comm _ (Real.log 2)]
    simpa only [zero_div] using hlog.div_const (Real.log 2)
  have hlim : Tendsto (fun n : ℕ => (a * C + Real.logb 2 K + Real.logb 2 n) / n)
      atTop (𝓝 0) := by
    simpa only [zero_add, ← add_div] using
      (tendsto_const_div_atTop_nhds_zero_nat (a * C + Real.logb 2 K)).add hbase
  obtain ⟨n, hn, hsmall⟩ :=
    ((eventually_gt_atTop (0 : ℕ)).and (hlim.eventually (gt_mem_nhds (sub_pos.mpr ha)))).exists
  refine ⟨n, hn, ?_⟩
  intro D hD hbound
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hone : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hle : (S : ℝ)^n ≤ K * n * D := by
    calc
      (S : ℝ)^n ≤ 2 * ((B : ℝ) * n + 1) * D := by exact_mod_cast hbound
      _ ≤ 2 * ((B : ℝ) * n + n) * D := by gcongr
      _ = K * n * D := by unfold K; ring
  have hlogs := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hle
  rw [Real.logb_pow, Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul hK.ne' hn'.ne'] at hlogs
  have hmain : a * (C + (n : ℝ)) < Real.logb 2 D := by
    linarith only [hlogs, (div_lt_iff₀ hn').mp hsmall]
  push_cast
  rw [Real.logb_pow, Nat.cast_pow]
  apply (lt_div_iff₀ (by positivity)).mpr
  calc
    a * ((C : ℝ) * n^2 + n^3) = (n : ℝ)^2 * (a * (C + (n : ℝ))) := by ring
    _ < (n : ℝ)^2 * Real.logb 2 D := mul_lt_mul_of_pos_left hmain (by positivity)

end Gen
