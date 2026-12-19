import Erdos406.AllBudgets
open Erdos406
/-!
Prints the reduction of the full conjecture to the family of sweeps.
Run after `lake build Erdos406.AllBudgets`:

    lake env lean tools/AllBudgets.lean
-/
#print Conjecture
#print BudgetsPass
#check @conjecture_of_budgets
#print axioms conjecture_of_budgets
