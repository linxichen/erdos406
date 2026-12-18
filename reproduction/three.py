"""Sharp bound for a family of Erdős's ternary-digit problem.

Run with Python 3. The proof below reduces all unbounded parameters to
the finite tests performed by this file. There are no dependencies.

THEOREM
For integers 0 <= i <= j <= ell, set n = 3^i + 3^j + 3^ell - 1.
Unless n is 2 or 8, the first ternary 2 of 2^n occurs at a position
at most j + 25, numbering from the units digit at 0. The constant is
best possible. The conclusion holds for every nonnegative exponent
congruent to n modulo 2 * 3^(j+25).

Context. Yi Yu's conditional result in the abstract indexed at
https://aixiv.online/abs/2612.02173 proposes j + 64. The lifting
argument uses the ideas of Ullberg and Audric
(https://aixiv.online/html/2612.05536v3, Lemma 2).

PROOF
Write g = -2. All exponents in the statement are even, so g^n = 2^n.
Set D_r = 3^(r+1), and define U_r by g^(3^r) = 1 + D_r U_r.
Starting with U_0 = -1, cubing gives

    U_(r+1) = U_r + D_r U_r^2 + (D_r^2 / 3) U_r^3.

Thus U_r is integral and its residue modulo 3^p is fixed once r+1 >= p.
Also, changing an exponent by a multiple of 3^s preserves g raised to
that exponent modulo 3^(s+1). Taking s = j+25 proves the congruence
claim and lets us replace ell by min(ell, j+25) throughout.

We use two forms of the same observation. For p <= r+1 and u >= 0,
the binomial theorem gives

    g^(3^r u) = 1 + D_r u U_r  (mod D_r * 3^p).

Consequently the block of p ternary digits in positions r+1 through r+p
of g^(a+3^r u), interpreted as a base-three integer modulo 3^p, is

    g^a u U_r              if 0 <= g^a < D_r,
    -(1 + u U_r) / 2       if a = -1,

where division by 2 uses its modular inverse. Indeed, the lower r+1
digits in the second case form (D_r - 1) / 2, a string of ones.
In both cases the indicated block is independent of r once r+1 >= p
and the condition on g^a holds.

1. If i <= 2, write n = (3^i - 1) + 3^j(1 + 3^(ell-j)).
   When j >= 25, use the first form with r = j and p = 25.
   The lower digits form 1, 4 or 256, all free of ternary 2.
   It suffices to test j = 25 with ell-j unchanged. Smaller j are
   tested directly.

2. If i >= 3 and j >= i+7, first consider 3^i - 1. Its power has
   a ternary 2 by i+7, as checked below for 3 <= i <= 7 and hence
   for every larger i by the second form with u = 1, p = 7, r = i.
   Adding 3^j + 3^ell preserves every digit through position i+7.

3. Otherwise i >= 3 and d = j-i is between 0 and 6. Write
   n = -1 + 3^i (1 + 3^d + 3^(ell-i)). For i >= 31 apply the
   second form with r = i and p = d+25 <= 31. The lower digits are
   all ones, so it suffices to test i = 31 with d and ell-j unchanged.
   Smaller i are tested directly.

The following exact computations exhaust these cases. The recorded
maximizer proves sharpness. In particular, a smaller universal constant
would fail at i=20, j=23, ell=29.
"""
def first_two(n, bound):
    x = pow(2, n, 3**(bound + 1))
    for p in range(bound + 1):
        if x % 3 == 2:
            return p
        x //= 3
    raise ValueError(f"No 2 through position {bound} for exponent {n}")

counts = [0, 0]
record = -1
witnesses = []
# Case with i >= 3 and j >= i + 7. The relative window stabilizes by i=7.
print("Single power offsets", [first_two(3**i - 1, i + 7) - i for i in range(3, 8)])
# All remaining cases after the reductions.
for i in range(32):
    for j in (range(i, 26) if i <= 2 else range(i, i + 7)):
        for ell in range(j, j + 26):
            n = 3**i + 3**j + 3**ell - 1
            if n in (2, 8):
                continue
            counts[int(i >= 3)] += 1
            p = first_two(n, j + 25)
            if p - j > record:
                record, witnesses = p - j, []
            if p - j == record:
                witnesses.append((i, j, ell, n, p))
print("Triple counts", counts, "total", sum(counts))
print("Largest offset from j", record)
print("Maximizers among representatives (i, j, ell, n, position)", witnesses)
