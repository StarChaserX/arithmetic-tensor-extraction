"""Exact finite checks of the four local maps. Python 3.10+, no packages.

Run with python verify_rate.py. The checks use small rational examples only.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import prod


def lagrange(nodes):
    """Coefficients in ascending degree, one cardinal polynomial per node."""
    for t in nodes:
        p = [F(1)]
        for u in nodes:
            if t != u:
                q = [F(0)] * (len(p) + 1)
                for i, a in enumerate(p):
                    q[i] -= a * u / (t - u)
                    q[i + 1] += a / (t - u)
                p = q
        yield p


def nonzero(table):
    return {k: v for k, v in table.items() if v}


def one_block(C):
    """Contract the input with the four maps before filtering any terms."""
    N = len(C)
    D = N - 1
    labels = range(N)
    nodes = range(1, 2 * N)
    out = defaultdict(F)
    by_node = []
    for t, L in zip(nodes, lagrange(nodes)):
        part = defaultdict(F)
        for x, y in product(labels, repeat=2):
            # Each term gives output label, z degree and scalar.
            A = [((x, v), 2*x*v, t**v) for v in labels]
            Ap = [((x, w), -x*x - 2*x*w, L[x+w]) for w in labels]
            B = [((g, y), g*g, F(t**g) / C[g][y]) for g in labels]
            Bp = [(y, 0, 1)]
            for terms in product(A, Ap, B, Bp):
                key, degrees, scalars = zip(*terms)
                part[sum(degrees), key] += C[x][y] * prod(scalars)
        by_node.append(nonzero(part))
        for k, a in part.items():
            out[k] += a
    out = nonzero(out)
    expected = {}
    # Visit every output coordinate, including those with unshared labels.
    for x, v, xp, w, g, y, yp in product(labels, repeat=7):
        if x == xp and y == yp and v + g == x + w:
            key = (x, v), (xp, w), (g, y), yp
            expected[(v-w)**2, key] = C[x][y] / C[g][y]
    assert out == expected
    assert min(d for d, _ in out) == 0
    assert max(d for d, _ in out) == D*D
    target = {((x, v), (x, v), (x, y), y): F(1)
              for x, v, y in product(labels, repeat=3)}
    assert {k: a for (d, k), a in out.items() if d == 0} == target
    print(f"N={N}: all {N**7} coordinate polynomials agree, "
          f"degrees {0} to {D*D}, {len(target)} leading terms.")
    return out, by_node, target


def parallel(N, h, blocks):
    """Sum products for the supplied GHZ labels and interpolate in z."""
    D = N - 1
    nodes = range(1, h*D*D + 2)
    out = defaultdict(F)
    for z, L in zip(nodes, lagrange(nodes)):
        weight = L[0]
        for block_tuple in blocks:
            values = []
            for block in block_tuple:
                v = defaultdict(F)
                for (degree, key), scalar in block.items():
                    v[key] += scalar * F(z)**degree
                values.append(nonzero(v).items())
            for terms in product(*values):
                keys, scalars = zip(*terms)
                out[keys] += weight * prod(scalars)
    return nonzero(out)


def check_reuse(N, h, first, by_node, target):
    """Route the three returned labels separately into the next parallel step."""
    routed = defaultdict(lambda: defaultdict(F))
    for keys, scalar in first.items():
        for bits in product(range(2), repeat=h):
            shared = []
            for leg in range(3):
                shared.append(tuple(2*k[leg][0] + b for k, b in zip(keys, bits)))
            if any(i >= len(by_node) for indices in shared for i in indices):
                continue
            assert shared[0] == shared[1] == shared[2]
            history = tuple((a[1], ap[1], b[1], bp) for a, ap, b, bp in keys)
            routed[history][shared[0]] += scalar
    pairs = {(v, v, y, y) for v, y in product(range(N), repeat=2)}
    assert set(routed) == set(product(pairs, repeat=h))
    all_indices = set(product(range(len(by_node)), repeat=h))
    for coeffs in routed.values():
        assert set(coeffs) == all_indices and set(coeffs.values()) == {1}
    # Each history has the identical tensor of fresh input labels.
    blocks = [tuple(by_node[i] for i in indices) for indices in all_indices]
    second = parallel(N, h, blocks)
    assert second == {k: F(1) for k in product(target, repeat=h)}
    print(f"N={N}, h={h}: {len(routed)} histories each restore "
          f"{len(all_indices)} input labels. Second interpolation agrees.")


def main():
    if not __debug__:
        raise RuntimeError("Use Python without -O to enable assertions.")
    for N in (2, 3, 4):
        C = [[F((-1)**((x & y).bit_count())) if N != 3 else
              F((-1)**(x+y) * (x+1), x+2*y+2) for y in range(N)]
             for x in range(N)]
        out, parts, target = one_block(C)
        h = 2 if N <= 3 else 1
        result = parallel(N, h, [(out,) * h])
        assert result == {k: F(1) for k in product(target, repeat=h)}
        print(f"N={N}, h={h}: interpolation gives {len(result)} unit terms.")
        if N == 2:
            check_reuse(N, h, result, parts, target)
    # Preparing a three-party diagonal tensor from one CZ.
    H = ((1, 1), (1, -1))
    for x, g in product(range(2), repeat=2):
        assert sum(H[x][y]*F(H[g][y], 2) for y in range(2)) == int(x == g)
    # Check the auxiliary size bound with exact integers.
    for n in range(1, 25):
        N = 2**n
        L = n*(N-1)**2 + 1
        J = N**n * (2**n * L)**n
        assert J <= 2**(4*n*n)*n**n
        if n == 2:
            assert J == 92416
    print("Helper construction and sizes verified.")
    # A singular, entrywise nonzero example.
    one_block([[F(x+1, y+2) for y in range(3)] for x in range(3)])


if __name__ == "__main__":
    main()
