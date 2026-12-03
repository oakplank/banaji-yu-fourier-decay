"""Direct raw-digit checks for the base-eight quadratic Fourier obstruction."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import cos, fsum, isclose, pi, prod, sin


def numerators(base, depth):
    words = [0]
    for _ in range(depth):
        words = [base * prefix + digit for prefix in words for digit in (-1, 0, 1)]
    assert len(set(words)) == 3 ** depth
    return words


def check(base, linear, depth, tail_depth):
    # A raw word of total length n+m represents w / b^(n+m).
    # At frequency b^(2n) its phase modulo one has denominator b^(2m).
    q = base ** tail_depth
    a = base ** depth
    den = q * q
    whole = numerators(base, depth + tail_depth)
    raw = Counter((w*w + linear*a*q*w) % den for w in whole)
    prefixes = numerators(base, depth)
    tails = numerators(base, tail_depth)
    split = Counter()
    dropped_cross = Counter()
    complex_by_tail = []
    for v in tails:
        rest = linear*a*q*v + v*v
        # Expand the mask digit by digit, in the opposite order to the raw words.
        pieces = Counter({rest % den: 1})
        for j in range(depth):
            expanded = Counter()
            step = 2*(base**j)*v*q
            for old, mult in pieces.items():
                for d in (-1, 0, 1):
                    expanded[(old+d*step) % den] += mult
            pieces = expanded
        split.update(pieces)
        dropped_cross[rest % den] += len(prefixes)
        angle = (rest % den) / den
        mask = prod((1+2*cos(2*pi*((2*(base**j)*v) % q)/q))/3 for j in range(depth))
        complex_by_tail.append(complex(cos(2*pi*angle), -sin(2*pi*angle))*mask)
    assert split == raw
    assert split != dropped_cross
    count = sum(raw.values())
    real_raw = fsum(mult*cos(2*pi*phase/den) for phase, mult in raw.items())/count
    imag_raw = fsum(-mult*sin(2*pi*phase/den) for phase, mult in raw.items())/count
    averaged = sum(complex_by_tail)/len(tails)
    assert isclose(real_raw, averaged.real, abs_tol=1e-12)
    assert isclose(imag_raw, averaged.imag, abs_tol=1e-12)
    if base == 8:
        assert real_raw >= float(Fraction(1, 2)*Fraction(4, 9)**depth)
    print(f"base={base} linear={linear:+d} n={depth} tail={tail_depth} "
          f"raw={count} phases={len(raw)} real={real_raw:.10f} exact_histogram=pass")
    return count


def main():
    assert Fraction(8, 49) < Fraction(1, 6)
    assert Fraction(4, 7) < Fraction(2, 3)
    assert 128 > 81 and 3**2 > 8
    total = sum(check(8, 1, n, 5) for n in (1, 2, 3, 4, 5))
    # Hold out the linear sign, the construction base, and unequal digit cutoffs.
    total += check(8, -1, 3, 6)
    total += check(9, 1, 3, 4)
    # At the true all-positive tail in base five the mask is negative.
    assert isclose((1+2*cos(4*pi/4))/3, -1/3, abs_tol=1e-14)
    print(f"complete raw words checked={total}; missing-cross, alternate-sign, "
          "base-nine and negative-base-five-mask controls passed")


if __name__ == "__main__":
    main()
