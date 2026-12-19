import Checks.BalancedNative.Result
import Erdos406.Local160
open Erdos406 Erdos406.Sparse Erdos406.Checks.BalancedNative
#check signedWeight18
#check signedTerms18
#print axioms signedWeight18
#print axioms signedTerms18

/-- The local prefix bound, with its finite hypothesis discharged by the sweep. -/
theorem signedPrefix160 (n r t : Nat) (he : n % 2 = 0) (ht : t % 3 ≠ 0)
    (hw : balancedPrefix n (r + 160) ≤ 16)
    (hc : (∃ a : Nat, Weights.PositiveCenter n r t a) ∨
          (∃ b : Nat, Weights.NegativeCenter n r t b)) :
    ∃ p : Nat, r < p ∧ p ≤ r + 160 ∧ trit n p = 2 :=
  balanced160_bound allChecked n r t he ht hw hc
#check signedPrefix160
#print axioms signedPrefix160

example (n : Nat) (hn : n > 8) (hs : Weights.balanced n ≤ 17) :
    ∃ p : Nat, (2^n / 3^p) % 3 = 2 := by
  apply Classical.byContradiction
  intro hx
  have h := signedWeight18 hn hx
  omega

example (n : Nat) (hn : n > 8) (pos neg : List Nat)
    (he : n + Weights.powSum neg = Weights.powSum pos)
    (hs : pos.length + neg.length ≤ 17) :
    ∃ p : Nat, (2^n / 3^p) % 3 = 2 := by
  apply Classical.byContradiction
  intro hx
  have h := signedTerms18 hn hx pos neg he
  omega
