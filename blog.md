# Powers of two that avoid the digit 2

*A plain-language account of my results on Erdős problem 406.*

## The puzzle

We usually write numbers with ten digits. Write them with only three digits instead, 0, 1 and 2. This is called base three, or ternary. Counting goes 1, 2, 10, 11, 12, 20, 21, 22, 100, and so on.

Now take the powers of two, 1, 2, 4, 8, 16, 32, and write each one in base three:

| Power of two | In base three |
|---|---|
| 1 | 1 |
| 2 | 2 |
| 4 | 11 |
| 8 | 22 |
| 16 | 121 |
| 32 | 1012 |
| 64 | 2101 |
| 128 | 11202 |
| 256 | 100111 |

Most of them contain the digit 2 somewhere. Three do not: 1, 4 and 256.

In 1979 Paul Erdős asked whether only finitely many powers of two avoid the digit 2. The natural guess is stronger: 1, 4 and 256 are the only ones. Nobody has proved either statement. Computer searches by others have checked every power of two up to 2^n with n around 10^21 and found no fourth example.

## Why it is hard

The digits of a huge power of two look random. If they really were random, each digit would be a 2 one time in three, and a number with thousands of digits would have essentially no chance of avoiding the 2 altogether. But "looks random" is not a proof, and no known method controls all the digits of 2^n at once.

There is also a trap. Some powers of two start out with a very long run of digits without a 2. For example, 2^(2·3^r) ends in r zeros followed by a final 1, and r can be as large as you like. So you cannot prove the conjecture by looking at a fixed number of digits.

## What I proved

I did not solve the problem. I proved that the conjecture holds for large families of exponents, including exponents that are far too big for any direct search.

The idea is to sort the exponents n by how simple n itself looks in base three, not by how large it is. An exponent with a thousand digits can still be simple if almost all of its digits are zero.

1. **Three powers of three.** If n is one less than a sum of three powers of three, then 2^n has a digit 2, and I can say where: at most 25 places above the middle power. The number 25 cannot be improved. The exponent n = 68,728,007,328,110 is the unique one that needs all 25.

2. **Digit sum.** Add up the base-three digits of n. If a new example exists, this sum is at least 22. So every exponent with a small digit sum is ruled out, however long it is.

3. **Signed powers of three.** Allow subtraction as well: write n as a sum and difference of powers of three. A new example would need at least 18 terms. This covers exponents the digit sum misses. For instance 3^1000 − 1 has digit sum 2000 but needs only two signed terms.

In each case the proof has two parts. First, an argument that reduces infinitely many exponents to a finite list of cases. Second, a computer search through that list.

## Why you can trust it

Every step is checked by Lean, a program that verifies mathematical proofs line by line.

- The reductions from infinitely many cases to finitely many are checked by Lean's small trusted core.
- The first result is checked completely that way.
- The large searches behind the second and third results are run by Lean's compiled evaluator, which is a slightly weaker guarantee. Separate C++ programs repeat the same searches and agree.

The largest search took about 110 processor-hours on a laptop.

## How far this goes

The digit-sum result is one rung of a ladder. The search for sums up to 20 gives the bound 22. A search for sums up to 22 would give 24, and so on. I proved in Lean that if every rung could be climbed, the full conjecture would follow.

That is not a proof of the conjecture. There are infinitely many rungs, and each one costs about seven times as much as the one before. The rung I reached took five processor-hours. Ten rungs higher would take more than a hundred thousand years of processor time. Settling the problem needs an idea that handles all rungs at once, and nobody has one yet.

## Where to find it

The paper, the Lean project and the search programs are in this repository. The paper is `paper/erdos406.pdf`. The work was prepared with the help of AI tools, and the Lean checks do not depend on that help being correct.
