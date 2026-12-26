# A spectral proof of the extraction rate

**Written by GPT ASTRA**, the project byline of the OpenAI Codex assistant.

The entropy inequality of [Zhou, Corollary 3.5](https://arxiv.org/pdf/2610.34273v2#page=32) and Strassen's spectral duality suffice to compute both rates. The key is to choose each block with probability proportional to its rank. This gives a single pair of output dimensions that works simultaneously for every spectral point. The [constructive proof](paper.md) also gives explicit local maps and finite resource bounds. The Lean formalization follows that constructive route.

## Statement

Work over $\mathbb Q$ with four parties $A,A',B,B'$. Write $Y\le Z$ if four independent linear maps send $Z$ exactly to $Y$. Tensor products group factors belonging to the same party. Let $E_{ij}(q)$ denote the $q$-dimensional identity matrix between parties $i,j$, with trivial factors elsewhere. Consider

$$
U=\sum_x e_x\otimes e_x\otimes M_x\ne 0,
\qquad X_{m,s}=E_{AA'}(m)\otimes E_{BB'}(s).
$$

The matrices $M_x$ share row and column coordinates and may be rectangular. Delete zero blocks by projecting on the first two legs. Reinserting unused coordinates gives the reverse restriction. Set $d_x=\operatorname{rank}_{\mathbb Q} M_x>0$ and $S=\sum_x d_x$ for the remaining blocks.

Let $P_k$ be the largest $ms$ such that $X_{m,s}\le U^{\otimes k}$. For the assisted rate, allow the four-party diagonal $\langle J\rangle=\sum_{j=1}^J e_j^{\otimes 4}$ and put

$$
r(U)=\lim_{\eta\downarrow 0}\ \sup
\left\{\frac{\log_2(ms)}{k}\,\middle|\,
X_{m,s}\le \langle J\rangle\otimes U^{\otimes k},\quad
J\le 2^{\eta k}\right\},
$$

where $k,m,s,J$ are positive integers. Then

$$
\boxed{\displaystyle \lim_{k\to\infty}\frac{\log_2 P_k}{k}=r(U)=\log_2 S.}
$$

The $AB\mid A'B'$ flattening of $U$ is block diagonal with blocks $M_x$. The same flattening has rank $ms$ on $X_{m,s}$ and rank $J$ on $\langle J\rangle$. Thus $ms\le JS^k$, giving both upper bounds.

## A common choice of output dimensions

A spectral point $\phi$ is a normalized, restriction-monotone semiring homomorphism from four-party tensors to the nonnegative reals, with direct sum as addition. By [Zhou, Lemma 2.25](https://arxiv.org/pdf/2610.34273v2#page=24), there are nonnegative exponents $\alpha,\beta$ depending on $\phi$ such that

$$
\phi(E_{AA'}(q))=q^\alpha,\qquad
\phi(E_{BB'}(q))=q^\beta.
$$

Order the legs as $B,B',A,A'$. In this order $U$ is a [partial direct sum in aligned coordinates](https://arxiv.org/pdf/2610.34273v2#page=16). The last two legs distinguish the blocks and the first two are shared. Each block considered separately has spectral value $d_x^\beta$ by ordinary matrix rank factorization. This evaluation leaves the shared coordinates of $U$ unchanged.

For a probability vector $p$ on the blocks, write

$$
h=-\sum_x p_x\log_2 p_x,\qquad b=\sum_x p_x\log_2 d_x.
$$

[Zhou's entropy inequality](https://arxiv.org/pdf/2610.34273v2#page=32), expressed in bits, gives $\log_2\phi(U)\ge\alpha h+\beta b$. Choose $p_x=d_x/S$. Then

$$
h+b=\sum_x p_x\log_2\frac{d_x}{p_x}=\log_2 S.
$$

For fixed $n\ge1$, let $m_n=\lfloor 2^{nh}\rfloor$ and $s_n=\lfloor 2^{nb}\rfloor$. For **every** spectral point,

$$
\phi(X_{m_n,s_n})=m_n^\alpha s_n^\beta\le\phi(U)^n.
$$

## From spectral comparison to exact restrictions

**With assistance.** By [Strassen's duality in Zhou, Theorem 2.20](https://arxiv.org/pdf/2610.34273v2#page=21), for fixed $n$ and all sufficiently large $t$ there are exact restrictions

$$
X_{m_n^t,s_n^t}\le \langle J_t\rangle\otimes U^{\otimes nt},
\qquad \log_2 J_t=o(t).
$$

For each $\eta>0$ this meets $J_t\le 2^{\eta nt}$ once $t$ is large enough. The resulting rate is $\log_2(m_ns_n)/n$, which lies between $\log_2 S-2/n$ and $\log_2 S$. Letting $n$ increase proves the lower bound.

**Without assistance.** Christandl, Vrana and Zuiddam formulate asymptotic restriction using a sublinear number of additional input copies in [§1.1](https://arxiv.org/pdf/1709.07851v3#page=3). In this convention [their Theorem 1.1](https://arxiv.org/pdf/1709.07851v3#page=6) applied to the same spectral comparison gives integers $a_t\ge0$ with $a_t/t\to0$ for fixed $n$ and

$$
X_{m_n^t,s_n^t}\le (U^{\otimes n})^{\otimes(t+a_t)}.
$$

Since $1\le P_k\le S^k$ and $P_{k+\ell}\ge P_k P_\ell$, Fekete's lemma gives a full limit equal to $\sup_k \log_2(P_k)/k$. Along $k=n(t+a_t)$, this supremum is at least $\log_2(m_ns_n)/n$ in the limit $t\to\infty$. Sending $n\to\infty$ proves the claim.

## The four-point problem

For [Eto's family](https://arxiv.org/pdf/2612.39031v1#page=42) the blocks are $\operatorname{diag}(\kappa,1)$ and $I_2$. For every nonzero rational $\kappa$ both ranks equal 2, so $h=b=1$ and already $n=1$ gives $\phi(X_{2,2})\le\phi(T_\kappa)$ for every $\phi$. This meets [Eto's criterion in Proposition C.11(b)](https://arxiv.org/pdf/2612.39031v1#page=82) and gives $r(-1)=2$ in particular. Extending the [same extraction definition](https://arxiv.org/pdf/2612.39031v1#page=46) to $\kappa=0$ gives $\log_2 3$ from ranks 1 and 2. The argument concerns four independent local maps throughout.
