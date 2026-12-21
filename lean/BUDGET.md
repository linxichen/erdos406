# The ordinary digit-sum test at any budget

Added on 2026-12-18, the last three files and the budget 20 run on 2026-12-19, the budget 22 run on 2026-12-20.
No Lean source of the original project was changed, and none of the new
modules is imported by the default target `Erdos406`. Nine files belong to
this addition.

| File | Purpose |
|---|---|
| `Erdos406/ChunksAt.lean` | The sweep of `Chunks.lean` with the budget as an argument |
| `Erdos406/Budget.lean` | The reduction of `Local122.lean` for any budget w and precision P ≥ 6 |
| `verify_budget.py` | Runs the sweep for a chosen w and P and assembles the theorems |
| `tools/KernelBudget8.lean` | Budget 8 by the kernel alone: digit sum at least 10 |
| `tools/Explore.lean` | Exploration only: how deep the search survives |
| `tools/UseBudget20.lean` | Prints the budget 20 theorems with their axioms |
| `tools/UseBudget22.lean` | The same for budget 22 at precision 180 |
| `Erdos406/AllBudgets.lean` | The full conjecture, reduced to the family of all sweeps |
| `tools/AllBudgets.lean` | Prints that reduction with its axioms |

## What a passing sweep proves

`Budget.lean` proves, with no finite-search hypothesis beyond the sweep itself,

```lean
theorem ordinary_ge_of_sweep (w P : Nat) (hP : 6 ≤ P) (hw : w % 2 = 0)
    (h : sweepAt .ordinary w P = true) {n : Nat}
    (hn : 8 < n) (hx : ¬ Weights.HasTwo n) : w + 2 ≤ Weights.ordinary n
```

together with `hasTwo_of_sweep` (the digit 2 as the conclusion) and
`ordinary_bound_at` (the digit lies in positions r+1 through r+P).
`sweepAt kind kind.budget p = sweep kind p` holds by `rfl`, so the budget 18
result of the original project is the case w = 18.

## Running it

```sh
lake build Erdos406.Budget
python3 verify_budget.py --budget 20 --precision 160 --workers 8
```

The theorems land in `Checks/Ordinary20P160Native/Result.lean` as
`digitSum22`, `digitTwo` and `localBound`. Repeat the command to resume.
`--kernel` replaces `native_decide` by `decide +kernel`. After a passing run,
`lake env lean tools/UseBudget20.lean` prints the three statements.

## Status

| Budget w | Precision | Proof mode | Result | Status |
|---|---|---|---|---|
| 8 | 50 | kernel only | digit sum ≥ 10 | passed, 36 s on one core (`lake env lean tools/KernelBudget8.lean`) |
| 12 | 86 | native | digit sum ≥ 14 | passed, 9 s on six workers |
| 18 | 122 | native | digit sum ≥ 20 | passed with the original `verify.py`, 132 s on twelve workers |
| 20 | 160 | native | digit sum ≥ 22 | passed, 1241 s on sixteen workers (`evidence/macos-arm64/ordinary-budget20-native.txt`). `../reproduction/ordinary.cpp` with weight 20 agrees |
| 22 | 180 | native | digit sum ≥ 24 | passed, 9838 s on sixteen workers (`evidence/macos-arm64/ordinary-budget22-native.txt`). `ordinary.cpp` with weight 22 and precision 180 agrees |
| 24 | 190 or more | native | digit sum ≥ 26 | **not run yet** |

Budget 8 at precision 49 leaves one surviving prefix, so 50 is the least
precision there.

## Choosing the precision and estimating the cost

The sweep passes at precision P when no prefix survives P output digits.
`tools/Explore.lean` reports the longest surviving prefix. Measured at center 0
on rows r = 3 to 150 (r = 2 to 150 for budget 16):

| Budget | 6 | 8 | 10 | 12 | 14 | 16 | 18 |
|---|---|---|---|---|---|---|---|
| Longest surviving prefix | 26 | 49 | 68 | 83 | 94 | 109 | 121 |

The other four centers stayed below these values. The last entry is the sharp
offset 122 of the original project minus one. The growth is 11 to 23 digits
for every two units of budget, so 160 leaves a wide margin at budget 20 and a
narrow one at budget 22. These numbers are measurements, not theorems.

One center-0 job at precision 160 took 8 to 9 seconds at budget 18 and about
60 seconds at budget 20 on an Apple M5 Pro. The whole budget 20 sweep has 491
jobs. It needed about 5 worker-hours on a fully loaded machine. The budget 22
sweep at precision 180 has 553 jobs and needed about 44 worker-hours. Each
further two units of budget multiply the cost by about eight.

```sh
lake env lean --run tools/Explore.lean ordinary 0 2 150 10 170
```

The arguments are mode, center, first r, last r, budget and precision. The
interpreter is slow above budget 12.

## The whole conjecture as a family of finite checks

`Erdos406/AllBudgets.lean` states Erdős problem 406 in full,

```lean
def Conjecture : Prop :=
  ∀ n : Nat, (∀ p : Nat, (2^n / 3^p) % 3 ≠ 2) ↔ (n = 0 ∨ n = 2 ∨ n = 8)
```

and proves with the kernel alone that it follows if the sweep passes at
arbitrarily large even budgets:

```lean
def BudgetsPass : Prop :=
  ∀ s : Nat, ∃ w P : Nat, s ≤ w ∧ w % 2 = 0 ∧ 6 ≤ P ∧ sweepAt .ordinary w P = true

theorem conjecture_of_budgets (h : BudgetsPass) : Conjecture
```

The reason is short. Every exponent has a finite digit sum, and a passing
sweep at budget w settles all exponents with digit sum at most w + 1.

This is a reduction, not a proof of the conjecture. `BudgetsPass` is an
infinite family of finite computations. The budgets up to 22 have been run,
each further two units cost about eight times more, and no argument is known
that covers all budgets at once. A sweep that fails at one precision may pass
at a higher one, so a failing run would not disprove anything either.

`BudgetsPass` also asks for more than the conjecture: for each budget, a bound
on the position of the digit 2 above r that does not depend on r. Whether it
follows from the conjecture is not known.

```sh
lake build Erdos406.AllBudgets
lake env lean tools/AllBudgets.lean
```
