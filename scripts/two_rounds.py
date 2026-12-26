"""Independent exact four-leg contraction for N=h=t=2, using stdlib only."""
from fractions import Fraction as Q
from functools import cache
from itertools import product
from math import comb, prod
from collections import defaultdict

bits = tuple(product(range(2), repeat=2))


def lagrange(r, ell):
    p, q = [k for k in (1, 2, 3) if k != ell]
    return Q((p*q, -p-q, 1)[r], (ell-p)*(ell-q))


@cache
def batch(a, ap, b):
    # Three independent incoming wires. Append two fresh bits on each leg
    # of Delta_4 and a common interpolation node from Delta_3.
    out = defaultdict(Q)
    for extra, j in product(bits, (1, 2, 3)):
        la, lap, lb = (tuple(1 + 2*r + s for r, s in zip(bits[i], extra))
                       for i in (a, ap, b))
        if any(4 in row for row in (la, lap, lb)):
            continue  # local zero column for the padded fourth node
        z = Q(j)
        weight = (-1)**(j-1) * comb(3, j)
        for x, y in product(bits, repeat=2):
            source = prod((-1)**(i*k) for i, k in zip(x, y))
            A = [(x, v, weight * prod(l**r * z**(2*i*r)
                  for l, i, r in zip(la, x, v))) for v in bits]
            Ap = [(x, w, prod(lagrange(i+r, l) * z**(-i*i - 2*i*r)
                   for l, i, r in zip(lap, x, w))) for w in bits]
            B = [(g, y, prod(l**r * z**(r*r) / (-1)**(r*k)
                  for l, r, k in zip(lb, g, y))) for g in bits]
            Bp = [(y, Q(1))]
            for (aa,v,c), (pp,w,d), (bb,u,e), (up,f) in product(A, Ap, B, Bp):
                key = tuple(map(bits.index, (aa, pp, bb, v, w, u, up)))
                out[key] += source*c*d*e*f
    return [(key, val) for key, val in out.items() if val]


def advance(state):
    result = defaultdict(Q)
    for (a, ap, b, i, ip, k, kp), val in state.items():
        for (aa, pp, bb, v, w, u, up), coeff in batch(a, ap, b):
            result[aa, pp, bb, 4*i+v, 4*ip+w, 4*k+u, 4*kp+up] += val*coeff
    return {key: val for key, val in result.items() if val}


def check(state, m, dim):
    total = 0
    for key in product(range(m), range(m), range(m), range(dim),
                       range(dim), range(dim), range(dim)):
        a, ap, b, i, ip, k, kp = key
        expected = int(a == ap == b and i == ip and k == kp)
        if state.get(key, 0) != expected:
            raise AssertionError((key, state.get(key, 0), expected))
        total += 1
    assert len(state) == m * dim**2
    print(f"aux={m}, pair={dim}: {total} entries, {len(state)} ones, "
          f"{total-len(state)} zeros")


if __name__ == "__main__":
    initial = {(r, r, r, 0, 0, 0, 0): Q(1) for r in range(4)}
    first = advance(initial)
    second = advance(first)  # pass actual coefficients before any checks
    projected = {key: val for key, val in second.items() if key[:3] == (0, 0, 0)}
    check(first, 4, 4)
    check(second, 4, 16)
    check(projected, 1, 16)
