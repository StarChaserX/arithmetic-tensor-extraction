import Gen.Defs
import Gen.Add
import Gen.Bound
import Gen.Mass

namespace Gen

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] {M : X → Matrix Y Z ℚ}

/-- Project onto one nonzero entry and normalize it on the first leg. -/
private theorem pure_unit (hs : 0 < mass M) : Pure M (Fin 1) (Fin 1) := by
  classical
  have hex : ∃ x y z, M x y z ≠ 0 := by
    by_contra! hz
    apply hs.ne'
    refine Finset.sum_eq_zero fun x _ => ?_
    have he : M x = 0 := Matrix.ext (hz x)
    rw [he, Matrix.rank_zero]
  obtain ⟨a, b, c, hn⟩ := hex
  refine ⟨fun _ x => if x = a then (M a b c)⁻¹ else 0, fun _ _ => 1,
    fun _ y => if y = b then 1 else 0, fun _ z => if z = c then 1 else 0, ?_⟩
  intro v w p q
  simp [mul_ite, Subsingleton.elim v w, Subsingleton.elim p q, hn]

private theorem pairs_upper (M : X → Matrix Y Z ℚ) (k : ℕ) :
    mass M ^ k ∈ upperBounds (pairs M k) := by
  rintro _ ⟨m, s, _, _, h, rfl⟩
  unfold hit at h
  simpa only [Fintype.card_fin, one_mul, mass_pow] using ex_bound (pure_ex h)

/-- The supremum is attained since the set of feasible products is nonempty and bounded. -/
theorem best_mem (hs : 0 < mass M) (k : ℕ) : best M k ∈ pairs M k := by
  have hp : 0 < mass (powM M k) := by rw [mass_pow]; exact pow_pos hs k
  exact Nat.sSup_mem ⟨1, 1, 1, zero_lt_one, zero_lt_one, pure_unit hp, rfl⟩
    ⟨_, pairs_upper M k⟩

theorem best_le (hs : 0 < mass M) (k : ℕ) : best M k ≤ mass M ^ k :=
  pairs_upper M k (best_mem hs k)

theorem best_pos (hs : 0 < mass M) (k : ℕ) : 0 < best M k := by
  obtain ⟨m, s, hm, h, _, he⟩ := best_mem hs k
  rw [he]
  exact Nat.mul_pos hm h

theorem hit_le {m s k : ℕ} (hm : 0 < m) (hs : 0 < s) (h : hit M k m s) :
    m * s ≤ best M k :=
  le_csSup ⟨_, pairs_upper M k⟩ ⟨m, s, hm, hs, h, rfl⟩

theorem best_mul (hs : 0 < mass M) (k l : ℕ) :
    best M k * best M l ≤ best M (k + l) := by
  obtain ⟨m, s, hm, hs', h, he⟩ := best_mem hs k
  obtain ⟨u, v, hu, hv, g, ge⟩ := best_mem hs l
  rw [he, ge, mul_mul_mul_comm]
  exact hit_le (Nat.mul_pos hm hu) (Nat.mul_pos hs' hv) (hit_add h g)

end Gen
