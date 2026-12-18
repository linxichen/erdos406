"""Brute-force checks of the statements that the Lean project proves.

    python3 crosscheck.py [BOX]

Python 3, no dependencies, about one second for the default BOX of 64.
Unlike three.py, nothing here uses the reductions of the proof: every ordered
triple i <= j <= l <= BOX is tested directly. A finite box proves nothing
about larger indices. It guards against a mistake in the statements.
"""
import sys


def first_two(n, limit):
    """Position of the first ternary digit 2 of 2^n among positions 0..limit, or None."""
    x = pow(2, n, 3 ** (limit + 1))
    for position in range(limit + 1):
        if x % 3 == 2:
            return position
        x //= 3
    return None


def digit_sum(n):
    total = 0
    while n:
        n, digit = divmod(n, 3)
        total += digit
    return total


def balanced_weight(n):
    """Number of nonzero digits of n in balanced ternary."""
    weight = 0
    while n:
        if n % 3:
            weight += 1
        n = (n + 1) // 3
    return weight


def valuation3(n):
    k = 0
    while n % 3 == 0:
        n //= 3
        k += 1
    return k


def check_triples(box):
    violations, equality, tested = [], [], 0
    for i in range(box + 1):
        for j in range(i, box + 1):
            for l in range(j, box + 1):
                n = 3 ** i + 3 ** j + 3 ** l - 1
                if n in (2, 8):
                    continue
                tested += 1
                position = first_two(n, j + 60)
                if position is None or position > j + 25:
                    violations.append((i, j, l, position))
                elif position == j + 25:
                    equality.append((i, j, l))
    assert not violations, violations
    assert equality == [(20, 23, 29)], equality
    print(f"Three powers: {tested} triples with l <= {box}, first 2 always by j + 25, "
          f"equality only at {equality[0]}")


def check_single_powers(last):
    assert first_two(3 ** 3 - 1, 60) == 10
    for i in range(4, last + 1):
        assert first_two(3 ** i - 1, i + 40) == i + 5, i
    print(f"One power: first 2 of 2^(3^i - 1) is at i + 5 for 4 <= i <= {last}, and at 10 for i = 3")


def check_witnesses():
    n = 3 ** 20 + 3 ** 23 + 3 ** 29 - 1
    assert n == 68728007328110 and first_two(n, 100) == 48
    ordinary = sum(3 ** k for k in (26, 26, 27, 28, 39, 40, 43, 48, 75, 86, 94,
                                    100, 104, 113, 113, 127, 131, 132))
    assert ordinary % 2 == 0 and digit_sum(ordinary) == 18 and valuation3(ordinary) == 26
    assert first_two(ordinary, 400) == 26 + 122
    balanced = (sum(3 ** k for k in (51, 72, 90, 110, 111, 140, 144, 148))
                - sum(3 ** k for k in (40, 42, 47, 57, 65, 96, 116, 142)))
    assert balanced % 2 == 0 and balanced_weight(balanced) == 16 and valuation3(balanced) == 40
    assert first_two(balanced, 400) == 40 + 148
    print("Witnesses: sharp triple at 48, digit sum 18 at 26 + 122, signed weight 16 at 40 + 148")


def check_centers():
    clean = [n for n in range(27)
             if all(pow(-2, n, 81) // 3 ** k % 3 != 2 for k in range(4))]
    assert clean == [0, 2, 8, 15, 18, 20, 24, 26], clean
    print("Centers: exponents mod 27 with no 2 among the lowest four digits are", clean)


def check_small_exponents(last):
    clean = []
    for n in range(last + 1):
        x = 2 ** n
        while x and x % 3 != 2:
            x //= 3
        if not x:
            clean.append(n)
    assert clean == [0, 2, 8], clean
    print(f"Full expansions: for n <= {last} only n = 0, 2, 8 avoid the digit 2")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O")
    check_triples(int(sys.argv[1]) if len(sys.argv) > 1 else 64)
    check_single_powers(400)
    check_witnesses()
    check_centers()
    check_small_exponents(3000)
