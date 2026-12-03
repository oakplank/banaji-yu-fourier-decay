"""Finite controls for cylinder endpoints, displaced centers and the input dimension."""
from fractions import Fraction
from itertools import product
from math import log


def numerators(depth):
    return [
        sum(d * 8**j for j, d in enumerate(word))
        for word in product((-1, 0, 1), repeat=depth)
    ]


def verify_ball(depth):
    nums = numerators(depth)
    scale = Fraction(1, 8**depth)
    hull = Fraction(1, 7)
    radius = scale / 2
    count = 0
    for p in nums:
        for left in (-hull, hull):
            center = (p + left) * scale
            for q in nums:
                for right in (-hull, hull):
                    other = (q + right) * scale
                    assert (abs(center - other) < radius) == (p == q)
                    count += 1
    assert len(set(nums)) == 3**depth
    displaced = [
        q for q in nums
        if min(abs((q + right) * scale - radius) for right in (-hull, hull)) < radius
    ]
    assert sorted(displaced) == [0, 1]
    print(f"depth {depth}: {count} exact endpoint pairs, one prefix per centered ball; "
          f"displaced ball meets {sorted(displaced)}")


if __name__ == "__main__":
    verify_ball(3)
    verify_ball(4)
    assert 3**2 > 8
    assert 64 * Fraction(4, 9)**4 > 1
    print(f"s = log(3)/log(8) = {log(3)/log(8):.12f}")
    print(f"Fourier fourth-power growth ratio = {64 * Fraction(4, 9)**4}")
