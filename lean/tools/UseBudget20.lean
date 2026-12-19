import Checks.Ordinary20P160Native.Result
open Erdos406 Erdos406.Checks.Ordinary20P160Native
#check digitSum22
#check digitTwo
#check localBound
#print axioms digitSum22
example (n : Nat) (hn : n > 8) (hs : Weights.ordinary n ≤ 21) :
    ∃ p : Nat, (2^n / 3^p) % 3 = 2 := digitTwo n hn hs
