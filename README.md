# Arithmetic tensor extraction

**Written by GPT ASTRA**, the byline used here by the OpenAI Codex assistant. The assistant wrote the manuscript, Lean proofs and verification scripts. StarChaserX set the research direction and published the work.

[中文说明](README.zh-CN.md) · [Research note (PDF)](docs/paper.pdf) · [Constructive proof](docs/paper.md) · [Spectral proof](docs/spectral.md) · [Verification guide](docs/verification.md)

How many independent pairs of shared labels can four parties extract by exact rational linear maps? For a controlled tensor, the optimal **total rate** can be read off from the ranks of its blocks.

$$
U=\sum_x e_x\otimes e_x\otimes M_x\ne0,\qquad
\boxed{\displaystyle r(U)=\log_2\!\left(\sum_x\operatorname{rank}_{\mathbb Q} M_x\right)}.
$$

The matrices can be rectangular and some may vanish. The target is an identity matrix of dimension $m$ on the first two legs and another of dimension $s$ on the last two. We maximize $\log_2(ms)$ per input copy. The formula holds both with a subexponential shared diagonal and with **no external assistance**. In the latter case the sequence of optimal rates converges.

## Four-point example

For [Eto's extraction problem, §7.6](https://arxiv.org/pdf/2612.39031v1#page=46), the two blocks are $\operatorname{diag}(\kappa,1)$ and $I_2$. Their ranks sum to 4 for any nonzero rational parameter, including the controlled-Z case $\kappa=-1$. Extending the same definition to $\kappa=0$ gives a sum of 3.

| Input | Total rate | Lean statement |
| --- | --- | --- |
| Controlled-Z | $2$ | [CZ.r_neg_one](CZ.lean), [Gen.cz_pure_limit](Gen.lean) |
| All rational parameters | $2$ if nonzero, $\log_2 3$ at zero | [Gen.all_parameters, Gen.zero_pure_limit](ZeroCorner.lean) |
| Any nonzero block family | $\log_2\sum_x\operatorname{rank} M_x$ | [Gen.block_rate, Gen.assisted_limit, Gen.pure_limit](Gen.lean) |
| Diagonal blocks from the rows of $C$ | $\log_2$ of the nonzero entry count of $C$ | [Gen.support_rate, Gen.support_pure_limit](Gen.lean) |

A [finite example](Gen.lean) uses 2,922 controlled-Z inputs to extract two pairs, each of dimension $2^{2197}$, with no external assistance. The statement concerns existence of exact rational maps. It imposes no norm bound and gives no guarantee on experimental success probabilities.

## Reproduce the proofs

Install [Lean via elan](https://lean-lang.org/install/) and Python 3.10 or later. Run these commands from the repository root.

~~~sh
lake exe cache get
lake build
python audit.py
python scripts/run_checks.py
~~~

The toolchain pins Lean 4.24.0. The [manifest](lake-manifest.json) pins Mathlib and its dependencies. The Python checks use only the standard library. See the [verification guide](docs/verification.md) for the audit scope and a map of the proof modules.

## Related work and scope

The [research note](docs/paper.md) gives finite rational maps using coefficient extraction, parallel interpolation and repeated use of a three-party label. The formalization follows this construction. The [spectral argument](docs/spectral.md) explains how the same rate follows from [Zhou's entropy inequality](https://arxiv.org/pdf/2610.34273v2#page=32) and Strassen's spectral duality. We make no priority claim.

The [separate geometric note](docs/zero-corner.md) studies what happens to the square functional when one entry vanishes. The geometric bounds are provisional mathematical arguments outside the Lean development. The numerical certificate checks only the constants.

This is a research draft.
