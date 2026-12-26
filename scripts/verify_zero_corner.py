"""Integer certificate for the strict bound F(T0)/log(2) < 3.937."""
from fractions import Fraction as Q


def verify():
    # Replace 2 sqrt(2) - 2 by a slightly larger rational number.
    d = Q(828428, 10**6)
    assert (d + 2) ** 2 > 8
    # Bound log2(1/q), log2(1/(1-2q)), log2(1/(1-q)) for q = 139/400.
    scale = 10_000
    powers = (15_250, 17_132, 6_160)
    for den, exponent in zip((139, 122, 261), powers):
        assert 400**scale < (den**scale << exponent)
    a, b, c = (Q(n, scale) for n in powers)
    ends = (2 * b + d * c, 2 * a + d * (a + c) / 2)
    assert max(ends) < Q(3937, 1000)
    print("Endpoint upper bounds:", *ends)
    print("Verified by integer inequalities: both are strictly below 3937/1000.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Please run without -O to enable the checks.")
    verify()
