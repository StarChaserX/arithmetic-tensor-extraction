"""Independent two-copy check of both interpolation sums over the rationals."""
from fractions import Fraction as Q
from itertools import product
from math import comb


C = [[Q(value) for value in row] for row in (
    ("2/3", "-5/7", "11/13"),
    ("-17/19", "23/29", "31/37"),
    ("41/43", "47/53", "-59/61"),
)]
labels = range(3)
nodes = range(1, 6)
aug = [[Q(ell**p) for p in range(5)] + [Q(ell == i) for i in nodes] for ell in nodes]
for p in range(5):
    divisor = aug[p][p]
    aug[p] = [x / divisor for x in aug[p]]
    for i in range(5):
        if i != p:
            aug[i] = [x - aug[i][p] * y for x, y in zip(aug[i], aug[p])]
inverse = [row[5:] for row in aug]


def coordinate(index, z):
    x, y, v, w, g = index
    total = Q()
    for ell in nodes:
        a = ell**v * z**(2*x*v)
        ap = inverse[x+w][ell-1] / z**(x*x + 2*x*w)
        b = ell**g * z**(g*g) / C[g][y]
        total += C[x][y] * a * ap * b
    return total


def target(index):
    x, y, v, w, g = index
    return int(x == g and v == w)


def combine(left, right, n=9):
    return sum((-1)**(j-1)*comb(n, j)*left[j-1]*right[j-1] for j in range(1, n+1))


samples = {}
for index in product(labels, repeat=5):
    x, y, v, w, g = index
    samples[index] = [coordinate(index, Q(j)) for j in range(1, 10)]
    for j, value in enumerate(samples[index], 1):
        assert value == ((v+g == x+w)*C[x][y]/C[g][y])*j**((g-x)**2)

counts = [0, 0, 0]
for i, j in product(samples, repeat=2):
    value = combine(samples[i], samples[j])
    assert value == target(i) * target(j)
    if samples[i][0] and samples[j][0]:
        counts[2-target(i)-target(j)] += 1
assert counts == [729, 1620, 900]
print("First layer:", len(samples), "entries, nonzero:", sum(bool(a[0]) for a in samples.values()))
print("Second layer:", len(samples)**2, "entries, target / one error / two errors:", counts)
extreme = samples[0, 0, 0, 2, 2]
assert combine(extreme, extreme, 8) == -40320*(C[0][0]/C[2][0])**2
print("Extreme error at 8 nodes:", combine(extreme, extreme, 8), "at 9:", combine(extreme, extreme))
