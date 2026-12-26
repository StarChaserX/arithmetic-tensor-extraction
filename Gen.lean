import Gen.Achievability
import Gen.Assisted
import Gen.PureLimit
import Gen.CZPure
import Gen.CZFinite
import Gen.DiagEx

/-! Exact extraction for controlled rational matrices. The variables X, Y and Z
are arbitrary finite alphabets. The two matrix dimensions need not agree. -/

open Filter Topology
noncomputable section
namespace Gen

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

/-- The full sequence of pure optima, with no shared index in its definition. -/
theorem pure_limit (M : X → Matrix Y Z ℚ) (h : M ≠ 0) :
    Tendsto (fun k : ℕ => Real.logb 2 (best M k) / k)
      atTop (𝓝 (Real.logb 2 (mass M))) :=
  pure_limit_of_achieve (mass_pos M h) (achieve M (mass_pos M h))

/-- Allowing a subexponential four-party diagonal tensor gives the same rate. -/
theorem assisted_limit (M : X → Matrix Y Z ℚ) (h : M ≠ 0) :
    Tendsto (fun η => sSup (rates M η)) (𝓝[>] 0) (𝓝 (Real.logb 2 (mass M))) :=
  assisted_of_achieve (mass_pos M h) (achieve M (mass_pos M h))

def rate (M : X → Matrix Y Z ℚ) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun η => sSup (rates M η))

theorem block_rate (M : X → Matrix Y Z ℚ) (h : M ≠ 0) :
    rate M = Real.logb 2 (↑(∑ x, (M x).rank : ℕ)) :=
  (assisted_limit M h).limUnder_eq

/-- In the CZ case the definition uses the original feasible predicate with J=1. -/
theorem cz_pure_limit :
    Tendsto (fun k : ℕ => Real.logb 2 (czBest k) / k) atTop (𝓝 2) :=
  cz_specialize (fun M hs => pure_limit_of_achieve hs (achieve M hs))

set_option exponentiation.threshold 4096 in
set_option maxRecDepth 4096 in
/-- The finite example from the manuscript, with the helper paid for in full. -/
theorem cz_2922 : CZ.feasible 2922 1 (2^2197) (2^2197) := by
  have hb : CZ.budget 13 ≤ 2^725 := by decide +kernel
  have ht := cz_pure_finite 13 725 hb
  rw [show (13 : ℕ)^3 = 2197 by decide, show (2197 : ℕ)+725 = 2922 by decide] at ht
  exact ht

/-- The parametric definition here is exactly the one in the CZ development. -/
theorem family_limit (κ : ℚ) (h : κ ≠ 0) :
    Tendsto (fun η => sSup (CZ.ratesK κ η)) (𝓝[>] 0) (𝓝 2) := by
  have hm := param_mass κ h
  have hs : 0 < mass (diag (CZ.signK κ)) := by rw [hm]; decide
  have ht := assisted_of_achieve hs (achieve _ hs)
  rw [param_rates, hm, show (↑(4 : ℕ) : ℝ) = 2 ^ (2 : ℕ) by norm_num,
    Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at ht
  exact ht

theorem family_rate (κ : ℚ) (h : κ ≠ 0) : CZ.r κ = 2 :=
  (family_limit κ h).limUnder_eq

variable [DecidableEq Y]

omit [Fintype X] [Fintype Y] in
theorem diag_ne {c : X → Y → ℚ} (h : c ≠ 0) : diag c ≠ 0 := by
  intro he
  apply h
  funext x y
  simpa [diag] using congrArg (fun M : X → Matrix Y Y ℚ => M x y y) he

theorem support_rate (c : X → Y → ℚ) (h : c ≠ 0) :
    rate (diag c) = Real.logb 2 (Fintype.card {p : X × Y // c p.1 p.2 ≠ 0}) := by
  rw [← diag_mass]
  exact (assisted_limit (diag c) (diag_ne h)).limUnder_eq

theorem support_pure_limit (c : X → Y → ℚ) (h : c ≠ 0) :
    Tendsto (fun k : ℕ => Real.logb 2 (best (diag c) k) / k) atTop
      (𝓝 (Real.logb 2 (Fintype.card {p : X × Y // c p.1 p.2 ≠ 0}))) := by
  rw [← diag_mass]
  exact pure_limit (diag c) (diag_ne h)

end Gen
