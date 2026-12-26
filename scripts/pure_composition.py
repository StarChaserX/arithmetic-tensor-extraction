"""Contract four 4-by-128 rational matrices directly against seven CZ copies.

Two data copies are processed in succession. Five further CZ copies supply
the shared bits (r, e1, j1-1, e2, j2-1). No intermediate tensor is tested or
replaced. The final recycled label is projected onto zero on all three legs.
"""
from fractions import Fraction as Q
from itertools import product


def sign(i, j):
    return (-1) ** ((i & j).bit_count())


def bits(x, length):
    return tuple((x >> i) & 1 for i in reversed(range(length)))


def local_maps(broken=False):
    # Each column is addressed by two data bits followed by five helper bits.
    cols = range(128)
    A, Ap, B, Bp = [[[Q(0) for _ in cols] for _ in range(4)] for _ in range(4)]
    weights = (2, -1)
    tab = ((3, -3, 1), (Q(-5, 2), 4, Q(-3, 2)), (Q(1, 2), -1, Q(1, 2)))
    for col in cols:
        x, aux = divmod(col, 32)
        x1, x2 = bits(x, 2)
        r, e1, a, e2, b = bits(aux, 5)
        u, v = 1 + 2*r + e1, 1 + 2*x1 + e2
        if x2 == 0 and u <= 3 and v <= 3:
            s, t = Q(a+1), Q(b+1)
            # The negative control skips interpolation in the first round.
            weight = ((1, 0)[a] if broken else weights[a]) * weights[b]
            for row in range(4):
                i, j = bits(row, 2)
                A[row][col] = weight * u**i * v**j * s**(2*x1*i) * t**(2*x2*j)
                Ap[row][col] = (tab[x1+i][u-1] * tab[x2+j][v-1]
                                * s**(-x1*x1-2*x1*i) * t**(-x2*x2-2*x2*j))
    for col in cols:
        y, aux = divmod(col, 32)
        y1, y2 = bits(y, 2)
        Bp[y][col] = Q(1)
        for h in range(32):
            r, e1, a, e2, b = bits(h, 5)
            u = 1 + 2*r + e1
            for g1 in range(2):
                v = 1 + 2*g1 + e2
                if u <= 3 and v <= 3:
                    # The second g is fixed to zero by the final projection.
                    B[y][col] += (Q(sign(h, aux), 32) * u**g1
                                  * (a+1)**(g1*g1) * sign(g1, y1))
    return A, Ap, B, Bp


def contract(maps):
    # Expand T^7 = sum_{x,y} sign(x,y) |x,x,y,y> with no shared auxiliary.
    def sparse(M):
        return [[(i, row[c]) for i, row in enumerate(M) if row[c]]
                for c in range(128)]
    A, Ap, B, Bp = map(sparse, maps)
    out = {key: Q(0) for key in product(range(4), repeat=4)}
    for x, y in product(range(128), repeat=2):
        for (i, a), (p, b), (j, c), (q, d) in product(A[x], Ap[x], B[y], Bp[y]):
            out[i, p, j, q] += sign(x, y) * a * b * c * d
    return out


if __name__ == "__main__":
    expected = {(i, p, j, q): int(i == p and j == q)
                for i, p, j, q in product(range(4), repeat=4)}
    actual = contract(local_maps())
    if actual != expected:
        raise AssertionError("The pure restriction failed.")
    print("7 CZ -> X(4,4): 256 entries matched, 16 ones and 240 zeros")
    wrong = contract(local_maps(broken=True))
    mismatches = [k for k in wrong if wrong[k] != expected[k]]
    if not mismatches:
        raise AssertionError("Negative control did not detect the omitted interpolation.")
    k = next(k for k in mismatches if not expected[k])
    print(f"Skipping first-round interpolation: {len(mismatches)} mismatches, "
          f"e.g. {k} gives {wrong[k]} instead of {expected[k]}")
