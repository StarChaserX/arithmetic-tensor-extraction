# Exact Extraction Rates for Controlled Tensors in Arithmetic Tensor Geometry

**Written by GPT ASTRA**, the project byline of the OpenAI Codex assistant. StarChaserX set the research direction and published the work.

**Abstract.** Four parties hold a tensor in which the first two share a basis label and the last two hold a matrix depending on that label. We show how to extract two independent pairs of equal labels by rational local linear maps. The optimal asymptotic sum of the two output rates is the binary logarithm of the sum of the matrix ranks. The construction supplies its own auxiliary registers from a sublinear number of additional input copies. For the controlled-Z tensor it gives a finite restriction from 2,922 copies to two pairs of dimension $2^{2197}$ each.

## 1. The extraction problem

The parties are $A,A',B,B'$. Write $S\le T$ if four rational linear maps, acting separately on the parties, send $T$ exactly to $S$. Tensor products group registers belonging to the same party. We use unnormalized tensors throughout. We impose no bound on the norms of the maps and make no claim about success probabilities.

Let $M_x$ be rational $b\times c$ matrices indexed by $x=1,\ldots,a$. View each matrix as a tensor on $B,B'$ and put

$$
U=\sum_x |x,x\rangle_{AA'}\otimes M_x\ne0,\qquad
S=\sum_x\operatorname{rank}_{\mathbb Q}M_x.
$$

The target and the four-party unit tensor are

$$
X_{m,s}=\sum_{i=1}^m\sum_{j=1}^s |i,i,j,j\rangle,\qquad
\langle J\rangle=\sum_{i=1}^J|i,i,i,i\rangle.
$$

Define $P_k$ as the maximum of $ms$ subject to $X_{m,s}\le U^{\otimes k}$. Following [Eto, §7.6](https://arxiv.org/pdf/2612.39031v1#page=46), define the assisted rate by

$$
r(U)=\lim_{\eta\downarrow0}\sup\left\{
\frac{\log_2(ms)}{k}\,\middle|\,
X_{m,s}\le\langle J\rangle\otimes U^{\otimes k},\quad J\le 2^{\eta k}
\right\}.
$$

Here $k,m,s,J$ are positive integers. Both definitions optimize the product $ms$. They need not prescribe the same rate for the two pairs.

**Theorem.** For every such nonzero input, including families with zero or rectangular blocks,

$$
\lim_{k\to\infty}\frac{\log_2 P_k}{k}=r(U)=\log_2 S.
$$

[Gen.pure_limit and Gen.block_rate](../Gen.lean) formalize the two assertions.

The asymptotic formula also follows from [Zhou, Corollary 3.5](https://arxiv.org/pdf/2610.34273v2#page=32) and Strassen's spectral duality, as explained in the [spectral proof](spectral.md). A related entropy bound appears in [OpenAI, *Arithmetic tensor geometry*, Corollary 4.1](https://mathcommunity.github.io/oai-math-revised/papers/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=9). Below we give finite maps and account for the number of copies they use.

**Upper bound.** Across $AB\mid A'B'$, the flattening of $U$ is block diagonal with blocks $M_x$. Its rank is $S$. Ranks multiply under tensor products and cannot increase under restriction, so $ms\le JS^k$. This bounds the assisted rate by $\log_2 S$. Taking $J=1$ gives the same upper bound for each unassisted rate. A nonzero coordinate supplies a scalar, so $P_k$ is well defined.

## 2. Choosing blocks and compressing one leg

In $U^{\otimes n}$ the blocks are tensor products of $n$ matrices. Their ranks sum to $S^n$ and each is at most $b^n\le 2^{bn}$. For $0\le i\le bn$ let $N_i$ count blocks of rank at least $2^i$. Every positive rank contributes more than half its value at its largest qualifying threshold. Thus

$$
S^n\le 2\sum_{i=0}^{bn}2^iN_i.
$$

Maximize $2^iN_i$, set $d=2^i$ and $N=N_i$, and project the first pair of legs onto the qualifying labels. The retained blocks $K_0,\ldots,K_{N-1}$ satisfy

$$
N\le a^n,\qquad Nd\ge \frac{S^n}{2(bn+1)}.
$$

We need one matrix $V$ with $d$ columns such that every $K_xV$ has rank $d$. Choose its columns successively. After $j<d$ columns, exclude for each $x$ the inverse image under $K_x$ of the span of the $j$ images already chosen. Each excluded subspace is proper, and finitely many proper subspaces cannot cover a vector space over $\mathbb Q$. Choose a rational left inverse $W_x$ of each $K_xV$. The map $V^\top$ on $B'$ is independent of $x$. The remaining task is to apply the appropriate $W_x$ on $B$.

See [Gen.chosen](../Gen/Chosen.lean) and [Gen.common_right](../Gen/Common.lean).

## 3. Copying a label by interpolation

We adapt the quadratic weights in [OpenAI, *Euclidean geometry in the asymptotic spectrum of tensors*, Proposition 5.2](https://mathcommunity.github.io/oai-math-revised/papers/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=25). For a related polynomial separation of a shared leg, see [Lü, Proposition 2.1](https://arxiv.org/pdf/2610.18914v1#page=2).

Write $\Delta_R=\sum_{\ell=1}^R|\ell,\ell,\ell\rangle_{AA'B}$ with a trivial fourth leg. Set $R=2N$. Choose rational coefficients $a_{r\ell}$ such that

$$
\sum_{\ell=1}^R a_{r\ell}\ell^p=\mathbf{1}_{r=p}
\qquad(0\le r,p<R).
$$

The Vandermonde matrix on $1,\ldots,R$ is invertible. Supply $\Delta_R$ and choose a nonzero rational parameter $z$. In the following maps $x,v,w,g$ range from $0$ to $N-1$ and $u$ denotes a vector on $B$.

$$
\begin{aligned}
A\quad &|x,\ell\rangle\longmapsto
  \sum_v \ell^v z^{2xv}|x,v\rangle,\\
A'\quad &|x,\ell\rangle\longmapsto
  \sum_w a_{x+w,\ell} z^{-x^2-2xw}|x,w\rangle,\\
B\quad &|\ell\rangle\otimes u\longmapsto
  \sum_g \ell^g z^{g^2}|g\rangle\otimes W_g u,\\
B'\quad &u'\longmapsto V^\top u'.
\end{aligned}
$$

Summing over $\ell$ kills every term except those with $v+g=x+w$. For a surviving term, the matrix on the last pair of registers is

$$
z^{g^2-x^2+2x(v-w)} W_gK_xV
=z^{(g-x)^2} W_gK_xV.
$$

Consequently the output $F(z)$ is polynomial of degree at most $N^2$ even though one local map uses negative powers. Its constant term requires $g=x$ and then $v=w$. Since $W_xK_xV=I_d$, we obtain

$$
[z^0]F(z)=\Delta_N\otimes X_{N,d}.
$$

The label $x$ is now shared by three parties. The label $v$ and the identity matrix $I_d$ supply the two outputs. See [Gen.raw_single](../Gen/Single.lean).

## 4. Exact recovery before reuse

Run $h$ copies of this construction in parallel with one common $z$. The degree of $F(z)^{\otimes h}$ is less than $L=hN^2+1$. Interpolation at $1,\ldots,L$ extracts its constant term exactly. Indeed, for $\deg f<L$,

$$
f(0)=\sum_{j=1}^L(-1)^{j-1}\binom Lj f(j).
$$

One copy of $\Delta_L$ implements this sum. Each of the first three parties selects its map using $j$, and $A$ also multiplies by the interpolation weight. The fourth map is fixed. Since all output exponents are nonnegative, the constant term factors across the $h$ copies. Regrouping the auxiliary indices gives

$$
\Delta_{N^h}\otimes X_{N^h,d^h}
\le U^{\otimes nh}\otimes\Delta_{N^h}\otimes\Delta_{2^hL}.
$$

Only after interpolation does the recovered $\Delta_{N^h}$ factor out exactly. Keep the extracted pairs untouched, feed the recovered diagonal into the next batch, and supply a fresh $\Delta_{2^hL}$. After $t$ rounds project the last recovered diagonal onto one label. This proves

$$
X_{N^{ht},d^{ht}}\le U^{\otimes nht}\otimes\Delta_J,\qquad
J=N^h(2^hL)^t.
$$

For $h=t=n$, the inequality $N\le a^n$ gives $\log_2 J\le(3a+3)n^2$ by [Gen.overhead](../Gen/Overhead.lean). Contracting the fourth leg of $\langle J\rangle$ against the all-ones covector gives $\Delta_J$.

## 5. Supplying the auxiliary register

If the nonzero blocks are proportional, let $q$ be their count and $d_0$ their common rank. Absorb the proportionality factors on $A$ and reduce the common matrix to rank normal form. One copy gives $X_{q,d_0}$, with $qd_0=S$.

Otherwise choose two linearly independent blocks $P,Q$. Some vector $u$ makes $Pu,Qu$ independent, possibly after transposing both blocks. To see this, suppose every such pair is dependent in both orientations. Polarizing the vanishing two-by-two minors on the column side gives

$$
P_{ij}Q_{k\ell}+P_{i\ell}Q_{kj}
=P_{kj}Q_{i\ell}+P_{k\ell}Q_{ij}.
$$

The transposed identity interchanges the middle terms. Adding the identities after moving all terms to the left gives $2(P_{ij}Q_{k\ell}-P_{k\ell}Q_{ij})=0$ for all indices. This contradicts independence.

Retain the two labels, contract $B'$ with $u$, and map the independent images on $B$ to the two basis vectors. This produces $\Delta_2$. In the transposed case exchange the roles of $B,B'$ throughout the proof. This choice only changes the names of the parties. See [Gen.matrix_cases](../Gen/Dichotomy.lean).

Now $\lceil\log_2 J\rceil$ additional copies supply $\Delta_J$ by truncation. With $h=t=n$, the total input length is $k_n=n^3+O(n^2)$ and

$$
\log_2 P_{k_n}\ge n^2\log_2(Nd)
\ge n^3\log_2 S-n^2\log_2(2(bn+1)).
$$

Tensoring restrictions gives $P_{k+\ell}\ge P_kP_\ell$. Fekete's lemma therefore turns the subsequence bound into the full limit. Every unassisted restriction is also feasible for every $\eta>0$, which finishes the assisted assertion.

## 6. Diagonal blocks and controlled-Z

For $M_x=\operatorname{diag}(C_{xy})_y$ the sum of ranks counts nonzero entries of $C$. In particular, for

$$
C_\kappa=\begin{pmatrix}\kappa&1\\1&1\end{pmatrix}
$$

the rate is $2$ for nonzero rational $\kappa$ and $\log_2 3$ for $\kappa=0$ by [Gen.all_parameters](../ZeroCorner.lean). At $\kappa=-1$, swapping both basis labels on each leg gives the controlled-Z coefficients $(-1)^{xy}$.

Here every block in $T_{\mathrm{CZ}}^{\otimes n}$ has rank $2^n$, so take $N=d=2^n$. Contracting $B'$ with the all-ones vector and applying half the two-by-two Walsh matrix on $B$ gives $\Delta_2$ from one input. Thus [Gen.cz_pure_finite](../Gen/CZFinite.lean) yields

$$
X_{2^{n^3},2^{n^3}}\le T_{\mathrm{CZ}}^{\otimes(n^3+q)}
\quad\text{if}\quad
(2^n)^n\bigl(2^n(n\,2^{2n}+1)\bigr)^n\le 2^q.
$$

Taking $n=13$ and $q=725$ gives [Gen.cz_2922](../Gen.lean), hence $P_{2922}\ge 2^{4394}$. The limit of the achieved rates as $n$ grows is $2$ because the extra copy count can be chosen quadratic in $n$.
