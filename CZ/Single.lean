import CZ.Defs
import CZ.Vander
import CZ.Square
import CZ.Inner

namespace CZ

/-- One copy of the label construction. The moment condition turns the net
exponent into a square, so only the matching label survives at zero. -/
theorem raw_single {N : ℕ} {Y : Type} (c : Fin N → Y → ℚ)
    (hc : ∀ x y, c x y ≠ 0) :
    Raw c (Fin (2*N-1+1)) (Fin N) (Fin N) (N^2) := by
  obtain ⟨b, _, a, hm⟩ := moments (2*N-1)
  refine ⟨fun z r v x i => if r = x then b i ^ v.val * z ^ (2*x.val*v.val) else 0,
    fun z s w x i => if s = x then
      a (x.val+w.val) i * (z ^ (x.val*x.val+2*x.val*w.val))⁻¹ else 0,
    fun z t y i => b i ^ t.val * z ^ (t.val*t.val) * (c t y)⁻¹, ?_⟩
  intro r s t v w y
  refine ⟨if s = r then (if r.val+w.val = v.val+t.val then c r y / c t y else 0)
      else 0, Nat.dist t.val r.val ^ 2, dist_bound r t, ?_, ?_⟩
  · by_cases hrs : s = r
    · subst s
      by_cases hrt : r = t
      · subst t
        have hsum : r.val+w.val = v.val+r.val ↔ v = w := by omega
        simp [target, hsum, hc, Nat.dist]
      · have hd : Nat.dist t.val r.val ≠ 0 := by unfold Nat.dist; omega
        simp [target, hrt, zero_pow (pow_ne_zero 2 hd)]
    · simp [target, hrs, Ne.symm hrs]
  · intro z hz
    unfold form
    rw [Finset.sum_eq_single r]
    · by_cases hrs : s = r
      · subst s
        simp only
        exact inner_sum b a hm r v w t (c r y) (c t y) z hz
      · simp [hrs]
    · intro x _ hx
      simp [Ne.symm hx]
    · simp

end CZ
