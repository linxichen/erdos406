import Checks.OrdinaryNative.Result
open Erdos406 Erdos406.Checks.OrdinaryNative
#check digitSum20
#check sharp122
#print axioms digitSum20
#print axioms sharp122
example (n : Nat) (hn : n > 8) (hs : Weights.ordinary n ≤ 19) :
    ∃ p : Nat, (2^n / 3^p) % 3 = 2 := by
  apply Classical.byContradiction
  intro hx
  have h := digitSum20 hn hx
  omega
