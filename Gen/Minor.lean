import Gen.Defs

namespace Gen

open Matrix

/-- Contract with `v`, select two slices, and use the inverse minor as a dual basis. -/
theorem minor_helper {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    (M : X → Matrix Y Z ℚ) (x x' : X) (v : Z → ℚ) (a b : Y)
    (h : (M x *ᵥ v) a * (M x' *ᵥ v) b ≠ (M x *ᵥ v) b * (M x' *ᵥ v) a) :
    Helper M (Fin 2) := by
  classical
  have hxx : x ≠ x' := by
    rintro rfl
    exact h (mul_comm _ _)
  let f (i : Fin 2) := if i = 0 then x else x'
  have hf : Function.Injective f := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [f, hxx, Ne.symm hxx]
  let Δ := (M x *ᵥ v) a * (M x' *ᵥ v) b - (M x *ᵥ v) b * (M x' *ᵥ v) a
  have hΔ : Δ ≠ 0 := sub_ne_zero.mpr h
  let c (t : Fin 2) := if t = 0 then (M x' *ᵥ v) b else -(M x *ᵥ v) b
  let d (t : Fin 2) := if t = 0 then -(M x' *ᵥ v) a else (M x *ᵥ v) a
  let B (t : Fin 2) (y : Y) :=
    (if y = a then c t / Δ else 0) + (if y = b then d t / Δ else 0)
  have dual (r t : Fin 2) :
      (∑ y, ∑ z, M (f r) y z * B t y * v z) = if r = t then 1 else 0 := by
    calc
      _ = ∑ y, (M (f r) *ᵥ v) y * B t y := by
        apply Finset.sum_congr rfl
        intro y _
        simp only [mulVec, dotProduct, Finset.sum_mul, mul_right_comm _ (B t y)]
      _ = ((M (f r) *ᵥ v) a * c t + (M (f r) *ᵥ v) b * d t) / Δ := by
        simp [B, mul_add, mul_ite, Finset.sum_add_distrib, add_div, mul_div_assoc]
      _ = _ := by
        rw [div_eq_iff hΔ]
        fin_cases r <;> fin_cases t <;> simp [f, c, d, Δ] <;> ring
  let A (r : Fin 2) (u : X) : ℚ := if u = f r then 1 else 0
  refine ⟨A, A, B, v, fun r s t => ?_⟩
  rw [Finset.sum_eq_single (f r)]
  · by_cases hrs : r = s
    · subst s
      simpa [A] using dual r t
    · simp [A, hrs, hf.eq_iff]
  · intro u _ hu
    simp [A, hu]
  · simp

end Gen
