import Erdos406.Budget
open Erdos406 Erdos406.Sparse

/-!
Kernel-only end-to-end test of the any-budget reduction in `Budget.lean`.
The budget 8 sweep at precision 50 is small enough for `decide +kernel`,
so the digit-sum bound 10 needs no `native_decide`.

    lake build Erdos406.Budget
    lake env lean tools/KernelBudget8.lean

About 40 seconds on one core. The axiom list printed at the end should be
`[propext, Classical.choice, Quot.sound]`.
-/

set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem sweep8 : sweepAt .ordinary 8 50 = true := by decide +kernel

/-- If n > 8 and 2^n has no ternary digit 2, the digit sum of n is at least 10. -/
theorem digitSum10 {n : Nat} (hn : 8 < n) (hx : ¬ Weights.HasTwo n) :
    10 ≤ Weights.ordinary n :=
  ordinary_ge_of_sweep 8 50 (by decide) (by decide) sweep8 hn hx

#check @digitSum10
#print axioms digitSum10
