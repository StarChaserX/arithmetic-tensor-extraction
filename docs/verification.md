# Reproducing the Lean proofs

Use a fresh checkout with Git, [elan](https://lean-lang.org/install/), and Python 3.10 or later. The [toolchain](../lean-toolchain) selects Lean 4.24.0 and the [manifest](../lake-manifest.json) pins the dependencies. Fetching Mathlib and its cache requires network access. All Python checks use the standard library.

~~~sh
git clone --branch v1.0.0 https://github.com/StarChaserX/arithmetic-tensor-extraction.git
cd arithmetic-tensor-extraction
lake exe cache get
lake build
python audit.py
python scripts/run_checks.py
~~~

If your Python executable is named `python3`, use that in both commands. Use normal Python mode so the assertions remain active. To limit parallelism on a small machine, set `LEAN_NUM_THREADS` to a small positive number before building.

## What the commands check

- **Build.** The default [Lake targets](../lakefile.toml) are [CZ](../CZ.lean), [Gen](../Gen.lean) and [ZeroCorner](../ZeroCorner.lean). These modules include all project proofs. The checkout contains the sources and dependency manifest. Compiled artifacts are ignored.
- **Audit.** [audit.py](../audit.py) screens the project source for placeholders and selected bypasses, then runs a Lean file which imports the built targets, checks concrete types, and prints the axiom dependencies of the listed results. It fails on any dependency outside `propext`, `Classical.choice` and `Quot.sound`. The source scan alone can be run with `python audit.py --static`. Run the full build and audit together after editing the declarations.
- **Exact arithmetic.** [run_checks.py](../scripts/run_checks.py) runs small rational examples and an integer certificate. These tests help check how the maps and numerical bounds work. The general extraction theorems are established in Lean.

## Reading the formalization

The order $S\le T$ means four independent rational linear maps send $T$ to $S$. Each local space can be relabeled through a bijection. Inputs, output dimensions and auxiliary dimensions are finite. The rate uses binary logarithms.

| Question | Where to look |
| --- | --- |
| What does a four-party restriction mean? | [CZ.Defs](../CZ/Defs.lean), [CZ.Dense](../CZ/Dense.lean) and [Gen.Defs](../Gen/Defs.lean). The unassisted predicate `Gen.Pure` has no shared auxiliary index. |
| Where is the upper bound? | [Gen.Bound](../Gen/Bound.lean) and [Gen.Mass](../Gen/Mass.lean) give the rank inequality and multiplicativity. |
| How are blocks chosen? | [Gen.Chosen](../Gen/Chosen.lean) uses [Gen.Select](../Gen/Select.lean) and [Gen.Common](../Gen/Common.lean) to keep high-rank blocks with a common right map. |
| How do the local maps work? | [CZ.Vander](../CZ/Vander.lean), [Gen.Single](../Gen/Single.lean), [Gen.Parallel](../Gen/Parallel.lean) and [Gen.Interpolate](../Gen/Interpolate.lean) recover the constant coefficient with exact rational nodes. |
| When is the shared label reused? | [Gen.Compose](../Gen/Compose.lean) and [Gen.Repeat](../Gen/Repeat.lean) compose only after recovering the diagonal factor. |
| How is external assistance removed? | [Gen.Dichotomy](../Gen/Dichotomy.lean), [Gen.Proportional](../Gen/Proportional.lean) and [Gen.Construction](../Gen/Construction.lean) cover both cases. The transpose branch exchanges the last two roles throughout. |
| Why does the entire sequence converge? | [Gen.Best](../Gen/Best.lean) proves attainment and supermultiplicativity. [Gen.PureLimit](../Gen/PureLimit.lean) and [Gen.Assisted](../Gen/Assisted.lean) turn [achievability](../Gen/Achievability.lean) into the two limits. |
| Where are the finite and parametric examples? | [Gen.CZFinite](../Gen/CZFinite.lean), [Gen](../Gen.lean), [CZ.Parameter](../CZ/Parameter.lean) and [ZeroCorner](../ZeroCorner.lean). |

## Finite examples

The formal construction uses $2N$ first-stage interpolation nodes and the degree bound $N^2$ for one block. Some small Python examples use the tighter $2N-1$ nodes and $(N-1)^2$ degree bound. Both recover the same requested coefficients. The finite input budgets may differ.

| Script | Check |
| --- | --- |
| [verify_rate.py](../scripts/verify_rate.py) | Coefficients for sizes 2, 3 and 4, parallel interpolation and label recovery. |
| [four_maps.py](../scripts/four_maps.py) | Coordinates of four explicit rational local maps. |
| [two_rounds.py](../scripts/two_rounds.py) | The recovered diagonal after two rounds, including all zero coordinates. |
| [interpolation.py](../scripts/interpolation.py) | Error terms for an example with two parallel blocks. |
| [pure_composition.py](../scripts/pure_composition.py) | A seven-copy unassisted example. A negative control omits the first interpolation and must produce mismatches. |
| [verify_zero_corner.py](../scripts/verify_zero_corner.py) | The rational constants in the [geometric note](zero-corner.md). This check does not formalize the geometric argument. |

The [alternative proof via the asymptotic spectrum](spectral.md) is a paper argument. The Lean proof constructs the restrictions directly. Interpreting the definitions in the literature and assessing priority remain separate from checking the formal statements.
