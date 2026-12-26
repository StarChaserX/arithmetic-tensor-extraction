"""Independent, exact contraction for n = h = t = 1, J = 8."""

from fractions import Fraction as Q
from itertools import product
from math import prod


def matrices():
    # Columns use 8*bit + 4*(j-1) + (ell-1), including the padded fourth node.
    A, Ap, B, Bp = [[[Q(0)] * 16 for _ in range(r)] for r in (4, 4, 4, 2)]
    lagrange = [
        [3, -3, 1],
        [Q(-5, 2), 4, Q(-3, 2)],
        [Q(1, 2), -1, Q(1, 2)],
    ]
    for col in range(16):
        bit, aux = divmod(col, 8)
        outer, inner = divmod(aux, 4)
        z, ell = Q(outer + 1), inner + 1
        Bp[bit][col] = Q(1)
        if ell == 4:
            continue
        for i in range(2):
            A[2*bit + i][col] = (2, -1)[outer] * ell**i * z**(2*bit*i)
            Ap[2*bit + i][col] = lagrange[bit+i][inner] * z**(-bit**2 - 2*bit*i)
            B[2*i + bit][col] = ell**i * z**(i*i) * (-1)**(i*bit)
    return A, Ap, B, Bp


def check(maps, target):
    unit = {(j, j, j, j): Q(1) for j in range(8)}
    cz = {(0, 0, 0, 0): 1, (0, 0, 1, 1): 1, (1, 1, 0, 0): 1, (1, 1, 1, 1): -1}
    source = {tuple(8*b + j for b, j in zip(bits, labels)): sign*scale
              for bits, sign in cz.items() for labels, scale in unit.items()}
    count = nonzero = 0
    for out in product(*(range(len(M)) for M in maps)):
        actual = sum(c * prod(M[r][k] for M, r, k in zip(maps, out, col))
                     for col, c in source.items())
        expected = Q(out in target)
        if actual != expected:
            raise ValueError((out, actual, expected))
        count += 1
        nonzero += bool(actual)
    print(f"{count} matched, {nonzero} ones, {count - nonzero} zeros")


if __name__ == "__main__":
    maps = matrices()
    check(maps, {(2*x+v, 2*x+v, 2*x+y, y) for x, v, y in product(range(2), repeat=3)})
    for x in range(2):
        projected = [M[2*x:2*x+2] for M in maps[:3]] + [maps[3]]
        check(projected, {(v, v, y, y) for v, y in product(range(2), repeat=2)})
