import Gen.Steps
import CZ.Vander
import CZ.Inner
import CZ.Square

namespace Gen

/-- The moments isolate matching labels at zero. For these labels the
contraction over `Y` is the identity because `W r` is a left inverse. -/
theorem raw_single {N d : ℕ} {Y : Type} [Fintype Y]
    (M : Fin N → Matrix Y (Fin d) ℚ) (W : Fin N → Matrix (Fin d) Y ℚ)
    (h : ∀ x, W x * M x = 1) :
    Raw M (Fin (2*N-1+1)) (Fin N) (Fin N) (N^2) := by
  obtain ⟨b, _, a, hm⟩ := CZ.moments (2*N-1)
  refine ⟨fun z r v x i => if r = x then b i ^ v.val * z ^ (2*x.val*v.val) else 0,
    fun z s w x i => if s = x then
      a (x.val+w.val) i * (z ^ (x.val*x.val+2*x.val*w.val))⁻¹ else 0,
    fun z t p y i => b i ^ t.val * z ^ (t.val*t.val) * W t p y, ?_⟩
  intro r s t v w p q
  refine ⟨if s = r then
      ∑ y, (if r.val+w.val = v.val+t.val then W t p y * M r y q else 0)
    else 0, Nat.dist t.val r.val ^ 2, CZ.dist_bound r t, ?_, ?_⟩
  · by_cases hrs : s = r
    · subst s
      by_cases hrt : r = t
      · subst t
        have hsum : r.val+w.val = v.val+r.val ↔ v = w := by omega
        simp only [hsum]
        by_cases hvw : v = w <;>
          simp [CZ.target, hvw, Nat.dist, ← Matrix.mul_apply, h, Matrix.one_apply]
      · have hd : Nat.dist t.val r.val ≠ 0 := by unfold Nat.dist; omega
        simp [CZ.target, hrt, zero_pow (pow_ne_zero 2 hd)]
    · simp [CZ.target, hrs, Ne.symm hrs]
  · intro z hz
    unfold form
    rw [Finset.sum_eq_single r]
    · by_cases hrs : s = r
      · subst s
        simp only [if_true]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hi := CZ.inner_sum b a hm r v w t (W t p y * M r y q) 1 z hz
        simp only [inv_one, mul_one, div_one] at hi
        rw [← hi]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      · simp [hrs]
    · intro x _ hx
      simp [Ne.symm hx]
    · simp

end Gen
