# Erdős problem 406 | Reference computations

These are the C++ and Python programs behind the paper in `../paper`, with the logs of their runs. They are computer-assisted partial results. The full conjecture remains open.

The Lean project in `../lean` proves the same statements without reading anything in this folder. The programs here are independent evidence. They are also much faster than the Lean replay: they read the exponent in blocks of four or five ternary digits. Read `../paper/erdos406.pdf` for the mathematical reduction, the prior work and the limits of the calculation.

## Quickest results to check

Run the following in this directory with Python 3.8 or later. No package is needed.

    python3 three.py
    python3 verifyrecords.py
    python3 crosscheck.py

`three.py` includes the mathematical proof of the three-power theorem as its docstring and tests the 7,226 representative triples plus five single-exponent checks. The maximum offset of the first digit 2 from the middle index is 25. Only (20,23,29) attains it.

`verifyrecords.py` checks all ordinary-sum witnesses recorded above the reporting threshold by independent modular powers. It also checks both examples below. These witness checks alone cannot establish the universal bounds.

`crosscheck.py` uses none of the reductions. It tests every ordered triple with largest index at most 64 directly, the family 3^i − 1 up to i = 400, the three witnesses, the table of centers, and all exponents up to 3,000. A finite box proves nothing about larger indices. It guards against a mistake in the statements.

## Full reproducibility

The C++ code was built with GCC on 64-bit Linux using GMP, its C++ interface, and OpenMP. Use a platform with 64-bit unsigned long. Run with assertions enabled. No online services are required. Each run can take several minutes or longer depending on the machine. The optional native CPU optimization can be removed for portability. The scripts assume the working directory is this folder.

    python3 tests.py balanced16.log
    export OMP_NUM_THREADS=8
    g++ -std=c++17 -O3 -march=native -fopenmp search.cpp -lgmpxx -lgmp -o search
    g++ -std=c++17 -O3 -march=native -fopenmp record.cpp -lgmpxx -lgmp -o record
    g++ -std=c++17 -O3 -march=native ordinary.cpp -lgmpxx -lgmp -o ordinary
    ./search 16 > balanced.new
    ./record 18 > record.new
    ./ordinary 18 > ordinary.new
    python3 tests.py balanced.new
    python3 verifyrecords.py record.new
    cmp ordinary18.log ordinary.new
    diff <(sort -n -k2,2 -k3,3 record18.log) <(sort -n -k2,2 -k3,3 record.new)

Use Bash for the last command. Parallel output order and elapsed times vary. The case set and all zero survivor counts are the main checks. The original balanced computation ran in disjoint batches selected by the optional extra arguments center, first r, and last r. Calling the program without filters covers the union. Each complete run should exit zero. A surviving branch would be an unresolved case, not a counterexample.

On macOS, `ordinary.cpp` builds with Apple clang and GMP from Homebrew. `search.cpp` and `record.cpp` also need OpenMP, for example from the Homebrew package libomp.

    clang++ -std=c++17 -O3 -I"$(brew --prefix)/include" -L"$(brew --prefix)/lib" ordinary.cpp -lgmpxx -lgmp -o ordinary

On 2026-12-18 this build of `ordinary.cpp` reproduced `ordinary18.log` byte for byte on an Apple M5 Pro in 142 seconds. On 2026-12-19 the same build ran weight 20 in 1,052 seconds with no survivor. Its output is `ordinary20.log`, which covers 491 cases with 4,504,504,959 nodes. `search.cpp` and `record.cpp` were not rerun on that machine. To repeat the weight 20 run:

    ./ordinary 20 > ordinary20.new
    cmp ordinary20.log ordinary20.new

On 2026-12-20 weight 22 was run at precision 180 in 8,625 seconds with no survivor: 553 cases, 37,888,889,373 nodes, depth 144. The output is `ordinary22.log`. Precision is a constant in the source, so this run used a copy with `P=160` changed to `P=180`:

    sed 's/P=160;/P=180;/' ordinary.cpp > ordinary180.cpp
    clang++ -std=c++17 -O3 -I"$(brew --prefix)/include" -L"$(brew --prefix)/lib" ordinary180.cpp -lgmpxx -lgmp -o ordinary180
    ./ordinary180 22 > ordinary22.new
    cmp ordinary22.log ordinary22.new

## Files and audit details

* search.cpp handles balanced ternary. Its output balanced16.log has columns for total budget, center a, valuation r, recursive walk calls, exact checkpoints, deepest checkpoint, surviving prefixes, and elapsed seconds. The deepest checkpoint does not measure the position of the first digit 2.
* tests.py compares scaled versions of the balanced search against a one-trit Python search. At precision 10 and weight 6 there are 3,478 surviving prefixes across 48 cases. At precision 40 and weight 7 there are 369 across 198 cases. These nonempty tests deliberately trigger the survivor exit code. It also checks the coverage of the saved logs. To rerun the full calculations use the C++ commands above. full-tests.log is the output of a complete run.
* record.cpp handles ordinary ternary digit sum with five-trit blocks. The first seven columns of record18.log have the same interpretation as for the balanced run. Column eight is the largest observed first-2 offset above 95, with 95 as the reporting floor. Column nine is a witness, or zero when the floor was not exceeded. Direct scanning begins at the first checkpoint with at least 60 digits processed. A witness may have a high power of three added to make its exponent even, which cannot change any tested output digit.
* ordinary.cpp is the second search for the ordinary-sum bound, using four-trit blocks and GMP residues. The field deepest in ordinary18.log is the running maximum recursion depth in trits. This run reached depth 116, so every eight-trit lookahead fit within precision 160. The run with weight 20, ordinary20.log, reached depth 132, so the same holds there. Use one of these two weights. The code is intended for the stated parameters.
* three.log is the output of three.py.
* All three searches work with g = -2. For even exponents its powers are the desired powers of 2. Lifting, the five centers, and parity stabilization follow Ullberg and Audric. The paper links their drafts. The optimization in search.cpp adds the nonnegative bias 121 times 3^35 before dividing by 243. The product with a negative digit uses defined unsigned arithmetic modulo 2^64. Since the final numerator is between zero and 3^40 - 1, the resulting unsigned value equals the required nonnegative integer.

## Examples

The signed-weight search shows that the first 2 occurs by r + 160 under the balanced budget of 16 and the conditions of Theorem 1.5(2) in the paper. The best possible offset for this budget lies between 148 and 160. To see the lower end, take the sum of powers of three at indices 51, 72, 90, 110, 111, 140, 144, 148 and subtract the sum at indices 40, 42, 47, 57, 65, 96, 116, 142. The resulting positive even exponent has r = 40 and its first 2 occurs at position 188.

The exponent 3^1000 - 1 has ordinary base-three digit sum 2,000 yet needs only two signed powers of three. Its first 2 occurs at position 1,005, as predicted by Proposition 1.2 in the paper.
