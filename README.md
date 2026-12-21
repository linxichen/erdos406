# Ternary digits of powers of two at sparse exponents

Erdős asked whether 1, 4 and 256 are the only powers of two with no digit 2 in base three ([Erdős problem 406](https://www.erdosproblems.com/406)). The question is open. This repository proves restrictions on the exponent of any further example, with a Lean 4 formalization, the reference C++ and Python computations, and a paper.

Write b(n) for the position of the first ternary digit 2 of 2^n, counting the units digit as position 0.

## Results

| Result | Checked by |
|---|---|
| **Three powers.** If n = 3^i + 3^j + 3^ℓ − 1 with i ≤ j ≤ ℓ and n ∉ {2, 8}, then b(n) ≤ j + 25. Equality holds exactly at (20, 23, 29). | Lean kernel |
| **One power.** b(3^i − 1) = i + 5 for every i ≥ 4, and b(26) = 10. | Lean kernel |
| **Digit sum.** If n > 8 and 2^n has no digit 2, the ternary digit sum of n is at least 24. For digit sum at most 18, a digit 2 occurs at most 122 positions above r, where n = a + 3^r t is the center decomposition of the paper, and 122 is sharp. | Lean with `native_decide` (553 cases at budget 22, 375 at budget 18), C++ |
| **Signed powers.** If n > 8 and 2^n has no digit 2, then n is not a sum of fewer than 18 signed powers of three. For even n with at most 16 nonzero balanced digits in positions 0 through r + 159, a digit 2 occurs at most 160 positions above r. | Lean with `native_decide` (798 cases), C++ |
| **Any budget.** A passing digit-sum sweep at an even budget w gives digit sum at least w + 2. Budget 8 is checked by the kernel alone. | Lean kernel |
| **The whole conjecture, conditionally.** If the digit-sum sweep passes at arbitrarily large even budgets, then 1, 4 and 256 are the only powers of two with no digit 2. The hypothesis is an infinite family of finite checks and is not proved. | Lean kernel |

Every reduction from unbounded parameters to finite checks is proved in Lean with the kernel alone. "Lean kernel" means no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. `native_decide` adds trust in the Lean compiler. The C++ searches are independent evidence that Lean never reads.

## Layout

| Folder | Contents |
|---|---|
| [`paper/`](paper) | `erdos406.tex` and the compiled `erdos406.pdf`. `research-note.pdf` is the original four-page note. |
| [`lean/`](lean) | The Lean 4.24.0 project. No Mathlib. Start with [`lean/README.md`](lean/README.md). |
| [`reproduction/`](reproduction) | C++ searches, Python checkers and their logs. Start with [`reproduction/README.md`](reproduction/README.md). |

## Quick start

Lean proofs, about half a minute after the toolchain download:

```sh
cd lean
sh check.sh
```

The three large sweeps are separate. On an Apple M5 Pro the first takes a few minutes, the second needed about 110 processor-hours and the third about 44. Each can be stopped and resumed:

```sh
python3 verify.py ordinary --workers 8
python3 verify.py balanced --workers 8
python3 verify_budget.py --budget 22 --precision 180 --workers 8
```

Python checks, a few seconds, standard library only:

```sh
cd reproduction
python3 three.py
python3 verifyrecords.py
python3 crosscheck.py
```

Paper:

```sh
cd paper
latexmk -pdf erdos406.tex
```

## Recorded runs

| Run | Platform | Outcome | Log |
|---|---|---|---|
| Clean build, audit, controls | Linux x86_64 | pass | `lean/evidence/linux-x86_64/` |
| Audit, standalone theorem, controls, kernel-only budget 8 | macOS arm64 | pass | `lean/evidence/macos-arm64/` |
| Ordinary sweep, 375 cases | Linux x86_64, 8 workers | pass, 344 s | `lean/evidence/linux-x86_64/ordinary-native.txt` |
| Ordinary sweep, 375 cases | macOS arm64, 12 workers | pass, 132 s | `lean/evidence/macos-arm64/ordinary-native.txt` |
| Balanced sweep, 798 cases | macOS arm64, 14 then 17 workers | pass, 7 h 15 min | `lean/evidence/macos-arm64/balanced-native-part1.txt` and `balanced-native-part2.txt` |
| Ordinary sweep at budget 20, 491 cases | macOS arm64, 16 workers | pass, 1241 s | `lean/evidence/macos-arm64/ordinary-budget20-native.txt` |
| Ordinary sweep at budget 22, 553 cases | macOS arm64, 16 workers | pass, 9838 s | `lean/evidence/macos-arm64/ordinary-budget22-native.txt` |
| C++ searches, 798 and 489 cases | 64-bit Linux | no survivor | `reproduction/*.log` |
| `ordinary.cpp` rerun, 489 cases | macOS arm64 | identical to `ordinary18.log`, 142 s | |
| `ordinary.cpp` at budget 20, 491 cases | macOS arm64 | no survivor, 1052 s | `reproduction/ordinary20.log` |
| `ordinary.cpp` at budget 22 and precision 180, 553 cases | macOS arm64 | no survivor, 8625 s | `reproduction/ordinary22.log` |

The balanced sweep was stopped once on purpose after 319 of its 639 blocks, to raise the number of workers, and resumed from the block cache. Part 1 is the log up to the stop. Part 2 is the resumed run, which ends with the final theorems and their axioms.

## Sources

`lean/` comes from the archive `Erdos406-Lean.zip` (SHA-256 `fd27f9fde3ec43335206d7dcc8c0f2fa81295f09a141d731262e9bd6f5fcd2f0`). `reproduction/` and `paper/research-note.pdf` come from `Erdos406-verification.zip` (SHA-256 `aa1c6d06a112fe47d3cc4b91fc9395ff96e27ac034e95d11ff9b2e5b9b2f61c9`). The program sources and logs are unchanged. The differences from the archives are:

* the Linux logs moved to `lean/evidence/linux-x86_64/`, the two `SHA256SUMS` files were dropped, and `lean/.gitignore` was merged into the top-level `.gitignore`;
* `lean/README.md` and `reproduction/README.md` were adapted to this layout;
* added to `lean/`: `Erdos406/ChunksAt.lean`, `Erdos406/Budget.lean`, `verify_budget.py`, `Erdos406/AllBudgets.lean`, `tools/KernelBudget8.lean`, `tools/Explore.lean`, `tools/UseBalanced.lean`, `tools/UseBudget20.lean`, `tools/UseBudget22.lean`, `tools/AllBudgets.lean`, `BUDGET.md` and the macOS logs;
* added to `reproduction/`: `crosscheck.py`, `ordinary20.log` and `ordinary22.log`;
* added `paper/erdos406.tex`, written from the research note and the Lean statements.

## Earlier work

The lifting method and the five centers follow [Ullberg](https://aixiv.online/html/2612.01791v4) and [Audric](https://aixiv.online/html/2612.05536v3), who obtained 14 and 16 where this project has 18. The three-power family was proposed by [Yu](https://aixiv.online/abs/2612.02173) with a conditional bound of j + 64. See also [Lagarias](https://arxiv.org/abs/math/0512006), [Saye](https://arxiv.org/abs/2202.13256) and [Dimitrov and Howe](https://arxiv.org/abs/2105.06440). No result from these sources is used as an axiom.

## License

MIT, see [`LICENSE`](LICENSE).
