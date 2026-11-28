"""Exact regression checks for A220119. The all-n theorem is in A220119Second.lean."""
from collections import defaultdict
from fractions import Fraction
from functools import cache
from math import comb

# Each tuple gives the variables in a linear factor 1 + sum(variables).
# Coordinates use the usual order a, b, c, d, e.
FACTORS = ((2,), (2, 3), (0,), (0, 2, 3, 4), (0, 1), (0, 1, 2, 3, 4))


@cache
def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


@cache
def weight(n, k):
    return choose(n, k) ** 2 * choose(n + k, n)


def direct_constant_term(n):
    coefficients = {(0, 0, 0, 0, 0): 1}
    for factor in FACTORS:
        for _ in range(n):
            expanded = defaultdict(int, coefficients)
            for exponents, value in coefficients.items():
                for i in factor:
                    if exponents[i] < n:
                        shifted = exponents[:i] + (exponents[i] + 1,) + exponents[i + 1:]
                        expanded[shifted] += value
            coefficients = expanded
    return coefficients.get((n,) * 5, 0)


def left_row(n, j):
    return sum(choose(j, k) * choose(n + k, n) ** 2 * choose(2 * n - j, n - j + k)
               for k in range(j + 1))


def right_row(n, j):
    return sum(weight(n, k) * choose(j + k, n) for k in range(n + 1))


def terminating_4f3(j, upper, lower):
    term = total = Fraction(1)
    for k in range(j):
        numerator = (k - j) * (upper[0] + k) * (upper[1] + k) * (upper[2] + k)
        denominator = (k + 1) * (lower[0] + k) * (lower[1] + k) * (lower[2] + k)
        term *= Fraction(numerator, denominator)
        total += term
    return total


def main():
    for n in range(9):
        direct = direct_constant_term(n)
        sequence = sum(weight(n, j) * right_row(n, j) for j in range(n + 1))
        assert direct == sequence, (n, direct, sequence)
        print(n, direct, flush=True)

    for n in range(81):
        for j in range(n + 1):
            left, right = left_row(n, j), right_row(n, j)
            assert left == right, (n, j, left, right)
            if n <= 20:
                d = n - j + 1
                prefactor = choose(2 * n - j, n)
                left_series = terminating_4f3(j, (n + 1, -n, n + 1), (d, 1, 1))
                right_series = terminating_4f3(j, (n + 1, 2 * n - j + 1, -j), (d, d, d))
                assert left == prefactor * left_series, (n, j, "left normalization")
                assert right == prefactor * choose(n, j) ** 2 * right_series, (n, j, "right normalization")

    print("Passed: 5-variable expansion n=0..8, binomial rows n=0..80, rational 4F3 n=0..20.")


if __name__ == "__main__":
    main()
