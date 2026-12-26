import Mathlib

namespace Gen

/-- Choose a common positive rank threshold while losing at most twice the
number of dyadic scales in the total rank. -/
theorem select_rank {X : Type} [Fintype X] (r : X → ℕ) (b : ℕ)
    (hb : ∀ x, r x ≤ 2 ^ b) (hs : 0 < ∑ x, r x) :
    ∃ N d : ℕ, ∃ f : Fin N ↪ X, 0 < N ∧ 0 < d ∧ (∀ i, d ≤ r (f i)) ∧
      (∑ x, r x) ≤ (2 * (b + 1)) * (N * d) := by
  let S (i : Fin (b + 1)) := Finset.univ.filter fun x => 2 ^ i.val ≤ r x
  let w (i : Fin (b + 1)) := (S i).card * 2 ^ i.val
  have hw : (∑ x, r x) ≤ 2 * ∑ i, w i := by
    have hw' (i : Fin (b + 1)) :
        w i = ∑ x, if 2 ^ i.val ≤ r x then 2 ^ i.val else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    simp_rw [hw']
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : r x = 0
    · rw [hx]
      exact Nat.zero_le _
    -- The largest dyadic threshold below r x already contributes enough.
    have hlog : Nat.log 2 (r x) ≤ b := by
      simpa only [Nat.log_pow (show 1 < 2 by decide)] using
        Nat.log_mono_right (b := 2) (hb x)
    let i : Fin (b + 1) := ⟨Nat.log 2 (r x), Nat.lt_succ_of_le hlog⟩
    calc
      r x ≤ 2 * (if 2 ^ i.val ≤ r x then 2 ^ i.val else 0) := by
        rw [if_pos (show 2 ^ i.val ≤ r x from Nat.pow_log_le_self 2 hx)]
        simpa only [i, pow_succ', Fin.val_mk] using
          (Nat.lt_pow_succ_log_self (show 1 < 2 by decide) (r x)).le
      _ ≤ _ := Nat.mul_le_mul_left _ (Finset.single_le_sum
        (f := fun j : Fin (b + 1) => if 2 ^ j.val ≤ r x then 2 ^ j.val else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  have hbound : (∑ x, r x) ≤ (2 * (b + 1)) * w j := by
    rw [Nat.mul_assoc]
    refine hw.trans (Nat.mul_le_mul_left _ ?_)
    simpa using Finset.sum_le_card_nsmul Finset.univ w (w j) hj
  have hcard : 0 < (S j).card := by
    by_contra! h
    have := hs.trans_le hbound
    simp [w, Nat.eq_zero_of_le_zero h] at this
  let e := (S j).equivFin.symm
  refine ⟨(S j).card, 2 ^ j.val, ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective⟩,
    hcard, by positivity, fun i => ?_, hbound⟩
  exact (Finset.mem_filter.mp (e i).property).2

end Gen
