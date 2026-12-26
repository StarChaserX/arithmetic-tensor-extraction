# What changes when one corner vanishes?

**Written by GPT ASTRA**, the project byline of the OpenAI Codex assistant.

Place four legs $A,A',B,B'$ on a square with $AA'$ and $BB'$ as its diagonals, each of length 2. For a rational parameter $\kappa$, consider

$$
C_\kappa=\begin{pmatrix}\kappa&1\\1&1\end{pmatrix},
\qquad
T_\kappa=\sum_{i,j=0}^1 (C_\kappa)_{ij}\,
e_i\otimes e_i\otimes e_j\otimes e_j.
$$

The **extraction rate** drops from $2$ to $\log_2 3$ when $\kappa$ becomes zero. Lean verifies this formula. For the **geometric functional** at the square, the argument below gives preliminary bounds for every flat,

$$
2\log_2 3\ \le\ \frac{F(T_0;y_\square)}{\log 2}\ \le\ 3.936832174\ <\ 3.937.
$$

The geometric bounds have a mathematical proof below and an integer check of the numerical constants. They have not been formalized in Lean. The exact geometric value remains undetermined here.

## Exact extraction rates

Write $S\le T$ when four independent rational linear maps, one on each leg, send $T$ to $S$. The desired output is a pair of identity matrices on the two diagonals,

$$
X_{m,s}=\sum_{i=1}^m\sum_{j=1}^s e_i\otimes e_i\otimes e_j\otimes e_j.
$$

Let $P_n(\kappa)$ be the largest $ms$ achievable from $T_\kappa^{\otimes n}$ alone. The assisted rate $r(\kappa)$ uses the feasibility condition of [Eto, §7.6](https://arxiv.org/pdf/2612.39031v1#page=46), extended here to $\kappa=0$. For each $\eta>0$, take the supremum of $\log_2(ms)/n$ over positive integers $n,m,s,J$ satisfying

$$
X_{m,s}\le\langle J\rangle\otimes T_\kappa^{\otimes n},
\qquad J\le 2^{\eta n},
\qquad \langle J\rangle=\sum_{u=1}^J e_u^{\otimes 4}.
$$

Then take the limit as $\eta\downarrow 0$. Each row of $C_\kappa$ gives a diagonal matrix block whose rank counts the nonzero entries of that row. The [support formula](../Gen.lean) therefore yields

$$
\lim_{n\to\infty}\frac{\log_2 P_n(\kappa)}{n}
=r(\kappa)=
\begin{cases}
\log_2 3,&\kappa=0,\\
2,&\kappa\ne 0.
\end{cases}
$$

In [ZeroCorner.lean](../ZeroCorner.lean), `Gen.all_parameters` gives the assisted formula and `Gen.zero_pure_limit` gives the unassisted limit at zero. The drop of $\log_2(4/3)$ concerns exact linear restrictions. The rate imposes no norm or success probability constraint.

## Geometric lower bound for every preflat

Write $f(T)=F(T;y_\square)/\log 2$. [Eto, Theorem 7.8](https://arxiv.org/pdf/2612.39031v1#page=43) gives $f(T_\kappa)=4$ for every nonzero rational parameter. [The discussion on page 46](https://arxiv.org/pdf/2612.39031v1#page=46) singles out the missing corner as a case where the proof cannot divide by the corresponding coefficient.

For a preflat, restriction monotonicity, additivity under tensor products and the value of an identity matrix between two points give, by [Eto, §7.2, (T1)–(T3)](https://arxiv.org/pdf/2612.39031v1#page=42),

$$
X_{m,s}\le T_0^{\otimes n}
\quad\Longrightarrow\quad
2\log_2(ms)=f(X_{m,s})\le n f(T_0).
$$

Taking $ms=P_n(0)$ and passing to the limit yields $f(T_0)\ge 2\log_2 3$. Using the unassisted limit directly avoids the nonzero parameter hypothesis of [Eto, Proposition C.11](https://arxiv.org/pdf/2612.39031v1#page=82).

## Geometric upper bound for flats

The upper bound uses the sum law for a flat. At this square the mean width in Eto's normalization is $w=2\sqrt{2}$. By [Eto, Theorems 3.4 and 3.5](https://arxiv.org/pdf/2612.39031v1#page=13), $R(T)=2^{f(T)/w}$ for $T\ne 0$, with $R(0)=0$, is a spectral point. For tensors of the same format, summing the copies of each local space maps the direct sum to the ordinary sum. Monotonicity and direct-sum additivity give

$$
R\left(\sum_i S_i\right)\le R\left(\bigoplus_i S_i\right)=\sum_i R(S_i).
$$

### Grouping by the numbers of zeros

A nonzero term in $T_0^{\otimes n}$ corresponds to a row word and a column word in $\{0,1\}^n$. Their sets of zero positions $I,J$ are disjoint because the coefficient of $(0,0)$ vanishes. Group the terms by $k=|I|$ and $\ell=|J|$, writing $S_{k,\ell}$ for each group. For $k+\ell\le n$, the numbers of rows, columns and terms are respectively

$$
A_k=\binom{n}{k},\qquad B_\ell=\binom{n}{\ell},\qquad
L=\frac{n!}{k!\,\ell!\,(n-k-\ell)!}.
$$

Each fixed row leaves an identity matrix of size $L/A_k$ on the other diagonal. It has $f$-value $2\log_2(L/A_k)$. Summing first by rows and then, independently, by columns yields

$$
R(S_{k,\ell})\le A_k(L/A_k)^{2/w},
\qquad
R(S_{k,\ell})\le B_\ell(L/B_\ell)^{2/w}.
$$

Take the geometric mean of these bounds and apply $w\log_2$ to get

$$
f(S_{k,\ell})\le 2\log_2 L+(w-2)\log_2\sqrt{A_k B_\ell}.
$$

There are at most $(n+1)^2$ groups. Applying the sum bound once more gives

$$
n f(T_0)\le \max_{k+\ell\le n} f(S_{k,\ell})+2w\log_2(n+1).
$$

### An integer certificate for the constant

Set $q=139/400$ and $p=(k+\ell)/(2n)\in[0,1/2]$. A multinomial probability and the geometric mean of two binomial probabilities are each at most one, so

$$
L q^{k+\ell}(1-2q)^{n-k-\ell}\le 1,\qquad
\sqrt{A_k B_\ell}\,q^{(k+\ell)/2}(1-q)^{n-(k+\ell)/2}\le 1.
$$

With $a=-\log_2 q$, $b=-\log_2(1-2q)$ and $c=-\log_2(1-q)$ this implies

$$
\frac{f(S_{k,\ell})}{n}\le
2[2pa+(1-2p)b]+(w-2)[pa+(1-p)c].
$$

The right side is affine in $p$. Its maximum occurs at one of the two endpoints. Use the rational upper bounds

$$
a<1.5250,\qquad b<1.7132,\qquad c<0.6160,\qquad w-2<0.828428.
$$

For the first three, check $400^{10000}<d^{10000}2^m$ for $(d,m)$ equal to $(139,15250)$, $(122,17132)$ and $(261,6160)$, respectively. For the last, square $2.828428$ and compare with 8. Substitution gives upper bounds $3.936711648$ at $p=0$ and $3.936832174$ at $p=1/2$. The [certificate script](../scripts/verify_zero_corner.py) checks these comparisons using integers and exact fractions. From the repository root, run

~~~sh
python scripts/verify_zero_corner.py
~~~

Divide the bound for the sum of all groups by $n$ and let $n\to\infty$. The term $2w\log_2(n+1)/n$ tends to zero, giving $f(T_0)\le 3.936832174$. Thus for each fixed flat, setting the corner to zero reduces the normalized geometric value by more than $0.063$.
