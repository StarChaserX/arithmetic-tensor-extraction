import Gen.Best

namespace Gen
open Filter Topology

/-- Supermultiplicativity propagates a strict rate bound from one block length
to every sufficiently large length. The rank bound gives the reverse inequality. -/
theorem pure_limit_of_achieve {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {M : X → Matrix Y Z ℚ} (hs : 0 < mass M) (h : Achieve M) :
    Tendsto (fun k : ℕ => Real.logb 2 (best M k) / k) atTop (𝓝 (Real.logb 2 (mass M))) := by
  have log_mono {u v : ℕ} (hu : 0 < u) (huv : u ≤ v) :
      Real.logb 2 u ≤ Real.logb 2 v :=
    Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr hu) (Nat.cast_le.mpr huv)
  have pos (k : ℕ) : (0 : ℝ) < best M k := Nat.cast_pos.mpr (best_pos hs k)
  have sub : Subadditive (fun k => -Real.logb 2 (best M k)) := by
    intro k l
    rw [← neg_add, neg_le_neg_iff, ← Real.logb_mul (pos k).ne' (pos l).ne', ← Nat.cast_mul]
    exact log_mono (Nat.mul_pos (best_pos hs k) (best_pos hs l)) (best_mul hs k l)
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨k, m, s, hk, hm, hsp, hitk, hrate⟩ := h a ha
    have hl : a < Real.logb 2 (best M k) / k :=
      hrate.trans_le (div_le_div_of_nonneg_right
        (log_mono (Nat.mul_pos hm hsp) (hit_le hm hsp hitk)) (Nat.cast_nonneg k))
    have he := sub.eventually_div_lt_of_div_lt (L := -a) hk.ne' (by
      rw [neg_div]
      exact neg_lt_neg hl)
    simpa only [neg_div, neg_lt_neg_iff] using he
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    apply lt_of_le_of_lt _ hb
    apply (div_le_iff₀ (Nat.cast_pos.mpr hk : (0 : ℝ) < k)).2
    have hu := log_mono (best_pos hs k) (best_le hs k)
    rwa [Nat.cast_pow, Real.logb_pow, mul_comm] at hu

end Gen
