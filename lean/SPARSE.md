# Running the sparse searches

The `sparse` executable recomputes the finite residue counts directly. It does not read the C++ logs. The executable and the formal statements use the same Lean definition of the search. A printed count alone does not add a theorem to Lean.

## Start with the controls

From the project directory, run these commands.

```sh
lake build sparse
lake exe sparse controls
```

The two balanced test batches should count **3,478** and **369** surviving prefixes across 48 and 198 cases, respectively. Each batch uses smaller parameters chosen to leave some survivors. The six ordinary tests should return 41, 19, 6, 11, 27 and 0. They include both negative centers, where the first ordinary exponent digit pays a reduced fee because of a borrow. The final line should be `Sparse controls passed.`

The balanced control totals came from the earlier independent Python and C++ searches. For an independent check on the ordinary controls, the following short Python program tries all 7-digit prefixes directly.

```python
def digit_sum(n):
    s = 0
    while n:
        n, d = divmod(n, 3)
        s += d
    return s

for a, r in [(0,3), (2,3), (8,3), (-1,3), (-3,3), (-3,4)]:
    survivors = 0
    for t in range(1, 3**7):
        n = a + 3**r * t
        if t % 3 and digit_sum(n) <= 8:
            y = pow(-2, n, 3**(r+8))
            if all(y // 3**i % 3 != 2 for i in range(r+1, r+8)):
                survivors += 1
    print(a, r, survivors)
```

## Individual checks and ranges

A case has a mode, a center a, an index r, a total budget and a precision P. An exponent has the form n = a + 3^r t, with t prime to 3. The search tests positions r+1 through r+P inclusive, starting the units digit at 0. For balanced mode, the budget counts nonzero digits in the balanced expansion of n. For ordinary mode, it counts the ternary digit sum of n. Both modes charge for the center.

These are quick examples with zero survivors.

```sh
lake exe sparse case ordinary -1 9
lake exe sparse case balanced 0 39 10 160
lake exe sparse range balanced 0 2 4 5 40
```

The range includes both endpoints. Omit the last two arguments to use the full parameters, or provide only the budget to keep precision 160. The CLI requires P ≥ 7. The command `lake exe sparse --help` displays the syntax. After the build, the same commands can run directly with `.lake/build/bin/sparse` on macOS and Linux.

For `case`, `range` and `all`, exit code 0 means no surviving prefixes. Code 1 with a survivor message means more checking is needed. A surviving prefix by itself says nothing about the remaining digits of the power. Code 2 indicates invalid arguments. An execution error should be investigated separately.

## Full runs are expensive

The implementation uses one digit at a time, exact natural numbers, and no C++ block optimizations. It runs serially. The signed sweep can plausibly take days on a single core. First benchmark a single lower-budget case, then increase the budget gradually. Runtime grows steeply with the budget. Separate processes can split disjoint ranges of r. Each case line is flushed immediately, so an interrupted batch can be resumed from the next missing r with `range`.

The following two commands are optional, substantial computations.

```sh
lake exe sparse all ordinary 18 160 > ordinary-160.log
lake exe sparse all balanced 16 160 > balanced-160.log
```

At these settings the expected final summaries give 489 ordinary cases and 798 balanced cases, each with zero survivors. The first sweep uses the original 160-position bound for the ordinary digit sum. The proof-producing runner uses the stronger 122-position bound, so you can skip this 160-position diagnostic. The sharper local bound in the research note can be tested separately at precision 122 with `lake exe sparse all ordinary 18 122`, which has 375 cases. These are expectations from the previous mathematical reduction and search. See README.md for the proof-producing runs and their verification status.

| Center | Balanced r at precision 160 | Ordinary r at precision 160 |
|---|---|---|
| 0 | 2–161 | 2–159 |
| 2 | 2–161 | 2–159 |
| 8 | 3–161 | 3–159 |
| −1 | 3–161 | 3–9 |
| −3 | 2–161 | 2–10 |

## What the code establishes

The search works modulo m = 3^(r+1+P). The base is g = −2, which agrees with 2 after raising to an even exponent. The inverse of g is (m−1)/2 modulo m. Each step offers 0, 1 and one other digit, namely −1 or 2. The first digit cannot be zero. The multiplier for the next position is obtained by cubing the previous multiplier modulo m.

In `Erdos406/Sparse.lean`, the unpruned relation `Reaches` records all allowed paths regardless of intermediate digit failures. The check `coherent` verifies that later moves cannot change earlier output digits. The theorem `reject_of_zero` proves that a zero count under this condition rules out every reachable final residue whose tested digits all avoid 2. It does not require an assumption about the C++ search. The small examples `balancedCase`, `borrowedCase` and `smallExclusion` are kernel checks. `jobSizes` checks the number of cases.

The lemmas `balanced_reaches` and `ordinary_reaches` in the two reachability modules connect the permissible paths to the respective exponent digit budgets. The main project documentation distinguishes the finite computation obligations from the mathematical reductions. Running the CLI repeatedly is optional if a separate proof step already computes the same obligations.
