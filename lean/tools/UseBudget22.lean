import Checks.Ordinary22P180Native.Result
open Erdos406 Erdos406.Checks.Ordinary22P180Native
#check digitSum24
#check digitTwo
#check localBound
#print axioms digitSum24
example (n : Nat) (hn : n > 8) (hs : Weights.ordinary n ≤ 23) :
    ∃ p : Nat, (2^n / 3^p) % 3 = 2 := digitTwo n hn hs
