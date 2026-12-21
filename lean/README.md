# Erdős 406 in Lean 4

The cleanest result is the sharp middle-index theorem. For every ordered triple of natural numbers i ≤ j ≤ ℓ, set n = 3^i + 3^j + 3^ℓ − 1 and exclude n = 2 and n = 8. A digit 2 occurs in the base-three expansion of 2^n by position j + 25, numbering the units digit zero. The first 2 is exactly there if and only if the triple is (20, 23, 29). The project also covers the two sparse-exponent reductions. The unrestricted Erdős conjecture remains open.

## Start here

The project pins Lean 4.24.0 and uses the bundled standard library. It has no Mathlib dependency and reads no C++ output. If needed, use the [Lean installation guide](https://lean-lang.org/install/) to install Lean and elan. Open a new terminal in this directory, which contains the lean-toolchain file. The first run may download the pinned release. Keep the pin: the proofs do not compile unchanged under Lean 4.31.0.

On macOS or Linux, run

```sh
sh check.sh
```

This builds the library, prints the statements and their axiom lists, and runs the small numerical controls. The last lines should include “Sparse controls passed.” and “PASS”. This quick check deliberately keeps the large computations separate.

For the three-power theorem alone, the single source file needs only Lean 4.24.0. Run it in this directory or use the explicit toolchain command outside the project.

```sh
lean Erdos406Triple.lean
# With elan, outside the project
lean +leanprover/lean4:v4.24.0 Erdos406Triple.lean
```

Use one command. The standalone edition duplicates the relevant declarations from the modular project. Do not import both editions into the same file. The extraction script is in tools/standalone.py.

## Recorded checks

The text files under evidence record the runs and are never read by the prover.

On Linux x86_64 (evidence/linux-x86_64) the test run passed a clean build, the standalone theorem, all small controls, and the two-job smoke test in both proof modes. All 375 ordinary cases then passed with native_decide, and Lean accepted the combined digit-sum and sharpness theorems. The ordinary run took about 5 minutes 44 seconds on eight workers. Lean also checked full-budget balanced jobs 160 and 161 (center 2, r = 2 and 3) as a sample.

On macOS arm64 (evidence/macos-arm64, an Apple M5 Pro, 2026-12-18) the clean build, the audit, the standalone theorem, the controls and both smoke tests passed. The ordinary run passed in 2 minutes 12 seconds on twelve workers. All 798 balanced cases then passed with native_decide, and Lean accepted signedWeight18 and signedTerms18. The balanced run took 7 hours 15 minutes, about 110 worker-hours. It was stopped once on purpose after 319 of the 639 blocks, to raise the number of workers from fourteen to seventeen, and resumed from the cache. Its log therefore has two parts, balanced-native-part1.txt and balanced-native-part2.txt. The files ordinary-audit.txt and balanced-audit.txt are the outputs of tools/UseOrdinary.lean and tools/UseBalanced.lean. On 2026-12-19 the digit-sum sweep at budget 20 (verify_budget.py, 491 jobs at precision 160) passed in 21 minutes on sixteen workers. It proves digitSum22, and its log is ordinary-budget20-native.txt. The files ordinary-budget20-audit.txt and all-budgets.txt are the outputs of tools/UseBudget20.lean and tools/AllBudgets.lean.

The mathematical reduction for the 798-job signed proof passes the kernel audit on its own. The earlier C++ search in ../reproduction is independent evidence.

## Verification map

| Statement | Lean declaration | What discharges it |
|---|---|---|
| A 2 by j + 25 for unbounded indices | Erdos406.middleIndexBound | Default kernel build |
| 25 is optimal and equality is unique | Erdos406.optimalConstant, Erdos406.equality_iff | Default kernel build |
| All congruent exponents, modulo 2 · 3^(j+25) | Erdos406.threePowers_congruent | Default kernel build |
| First 2 at i+5 for n = 3^i − 1, i ≥ 4 | Erdos406.singleFirst | Default kernel build |
| Concrete ordinary and balanced witnesses | Erdos406.ordinaryFirst, Erdos406.balancedFirst | Default kernel build |
| Ordinary digit sum at least 20 and sharp local offset 122 | Erdos406.Sparse.ordinary20_at122, ordinary122_sharp | Default reduction plus the ordinary sweep |
| At least 18 signed terms and a local prefix bound | Erdos406.Sparse.signed18, balanced160_bound | Default reduction plus the balanced sweep |
| Digit sum at least w + 2 from a sweep at any even budget w | Erdos406.Sparse.ordinary_ge_of_sweep | Erdos406.Budget plus a sweep, see BUDGET.md. Budget 22 gives 24 |
| The full conjecture, if the sweep passes at arbitrarily large even budgets | Erdos406.conjecture_of_budgets | Erdos406.AllBudgets, kernel only. The hypothesis is not proved, see BUDGET.md |

The mathematical statements are printed by `lake env lean Audit.lean`. In particular, inspect the left-hand hypotheses of each theorem. A theorem taking a Boolean equality as an argument still needs a proof of that equality. The default build verifies the reductions to finite checks. It proves the three-power theorem outright.

## Run the optional proofs

Use Python 3.9 or later. The script depends only on its standard library. Start with the two small jobs to test the toolchain and the proof combiner.

```sh
python3 verify.py smoke
python3 verify.py smoke --kernel
```

For the main computations, run each command separately. Set the number of simultaneous Lean processes according to available memory and CPU.

```sh
python3 verify.py ordinary --workers 4
python3 verify.py balanced --workers 4
```

The ordinary run covers 375 jobs in 76 blocks at precision 122. That precision proves both the digit-sum bound and the sharp offset with fewer cases than the original 160-position calculation. The balanced run covers 798 jobs in 639 blocks at precision 160. Its cost is much greater: about 110 worker-hours on an Apple M5 Pro. Allow for many hours or days, depending on the machine. No progress line appears until a whole block finishes. For a single full-budget sample, try `python3 verify.py balanced --block 160`. This checks two comparatively light jobs. It prints PARTIAL and never claims a whole-sweep proof.

To resume, repeat the same command in the same directory. Completed blocks are cached under .lake/build/lib/lean/Checks with hashes of source, platform, compiler version and compiled output. A partially written block is checked again. The final theorem is rebuilt on every whole run. Use `--fresh` to ignore the proof-block cache. Use `--emit-only` to inspect the Lean sources without launching the computation. Generated files under Checks are managed by the script. Keep personal edits elsewhere.

After successful native runs, the final files are Checks/OrdinaryNative/Result.lean and Checks/BalancedNative/Result.lean. The script prints the axiom lists and a PASS line. You can then import the corresponding module in a separate Lean file. For example, after the ordinary run, save the following as Inspect.lean and run `lake env lean Inspect.lean`.

```lean
import Checks.OrdinaryNative.Result
#check Erdos406.Checks.OrdinaryNative.digitSum20
#print axioms Erdos406.Checks.OrdinaryNative.digitSum20
#check Erdos406.Checks.OrdinaryNative.sharp122
```

An example that uses the result for every exponent above 8 with digit sum at most 19 is included. Run `lake env lean tools/UseOrdinary.lean` after the native ordinary proof passes.

After the balanced run, the analogous names are Erdos406.Checks.BalancedNative.signedWeight18 and Erdos406.Checks.BalancedNative.signedTerms18. The allChecked theorem also discharges the hypothesis of Erdos406.Sparse.balanced160_bound when you import Erdos406.Local160. Run `lake env lean tools/UseBalanced.lean` to print all three statements with their axioms.

After the budget 20 run of verify_budget.py, the names are Erdos406.Checks.Ordinary20P160Native.digitSum22, digitTwo and localBound. Run `lake env lean tools/UseBudget20.lean` to print them. After the budget 22 run at precision 180 they are Erdos406.Checks.Ordinary22P180Native.digitSum24, digitTwo and localBound, printed by tools/UseBudget22.lean. That run passed on 2026-12-20 in 2 hours 44 minutes on sixteen workers, with the log ordinary-budget22-native.txt. BUDGET.md describes these runs and the reduction of the full conjecture to the sweeps at all budgets.

## What is trusted

The default proofs use Lean’s kernel and the standard axioms propext, Classical.choice and Quot.sound, or a subset of these. The finite table uses `decide +kernel`. Neither the standalone proof nor the default project uses a proof placeholder, custom axiom, external solver, or native decision procedure.

The optional runner normally uses `native_decide` for the costly leaf computations. This adds Lean.ofReduceBool and Lean.trustCompiler to the audit. The [Lean 4.24 tactic reference](https://lean-lang.org/doc/reference/4.24.0/Tactic-Proofs/Tactic-Reference/) explains this distinction. If compiler trust is unacceptable, `--kernel` generates `decide +kernel` leaves in a separate directory. This mode works for the included small smoke test. A full kernel sweep is experimental and may exceed time or memory limits by a large margin.

Python emits source files, schedules Lean, and caches successful builds. Lean checks each block’s exact starting index and length. The theorems join and finish enforce contiguous coverage of the complete job list. A successful count printed by the diagnostic executable alone is insufficient. See SPARSE.md for the optional numerical controls.

## Proof guide

1. Power.lean proves the modular exponentiation loop and the digit test correct. Period.lean and Shift.lean cap the last gap and treat widely separated indices.
2. Scale.lean, ScaleOdd.lean and ScaleEven.lean prove the digit shifts used for unbounded indices. Finite.lean and Rows check all 7,228 representative triples, including the two excluded ones. Triple.lean transfers the remaining 7,226 checks to arbitrary indices. Witness.lean proves sharpness.
3. Weights.lean and Centers.lean normalize exponent costs. Stability.lean and CapWindow.lean reduce the unbounded valuation. Reach.lean, ReachOrd.lean, Paths.lean and Window.lean prove that every admissible exponent follows a legal path with the right modular residue.
4. Sparse.lean proves pruning sound. Chunks.lean combines the checked jobs. Reduction.lean derives the weight bounds. Local122.lean and Local160.lean prove the sharper ordinary offset and the local balanced prefix statement under the relevant checks.

The number-theoretic starting points are [Lagarias](https://arxiv.org/abs/math/0512006), [Ullberg](https://aixiv.online/html/2612.01791v4), [Audric](https://aixiv.online/html/2612.05536v3) and the [indexed abstract of Yu](https://aixiv.online/abs/2612.02173). No result from these sources is imported as a Lean axiom. The formalization checks the mathematical statements and does not establish priority.
