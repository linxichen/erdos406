import Erdos406.Budget

/-!
# The whole conjecture as a family of finite checks

Erdős problem 406 asks whether 1, 4 and 256 are the only powers of two with
no digit 2 in base three. This file proves that the statement follows if the
ordinary sweep passes at arbitrarily large even budgets, each at a precision
of its own. Every hypothesis `sweepAt .ordinary w P = true` is a finite
computation.

Nothing here says that all of them pass. The budgets that have been run are
listed in BUDGET.md, and no argument is known that covers every budget.
-/

namespace Erdos406

open Sparse

/-- Erdős problem 406: 1, 4 and 256 are the only powers of two whose
ternary expansion has no digit 2. -/
def Conjecture : Prop :=
  ∀ n : Nat, (∀ p : Nat, (2^n / 3^p) % 3 ≠ 2) ↔ (n = 0 ∨ n = 2 ∨ n = 8)

/-- Beyond every bound there is an even budget at which the ordinary sweep
passes, at some precision. -/
def BudgetsPass : Prop :=
  ∀ s : Nat, ∃ w P : Nat, s ≤ w ∧ w % 2 = 0 ∧ 6 ≤ P ∧ sweepAt .ordinary w P = true

private theorem clean_digits (m k : Nat) (hm : m < 3^k)
    (hd : ∀ p, p < k → (m / 3^p) % 3 ≠ 2) (p : Nat) : (m / 3^p) % 3 ≠ 2 := by
  by_cases hp : p < k
  · exact hd p hp
  · have hle : 3^k ≤ 3^p := Nat.pow_le_pow_right (by decide) (by omega)
    have hz : m / 3^p = 0 := Nat.div_eq_of_lt (by omega)
    rw [hz]; decide

/-- If the budgets pass, every exponent above 8 gives a digit 2. -/
theorem hasTwo_of_budgets (h : BudgetsPass) (n : Nat) (hn : 8 < n) :
    ∃ p : Nat, (2^n / 3^p) % 3 = 2 := by
  obtain ⟨w, P, hs, hw, hP, hrun⟩ := h (Weights.ordinary n)
  exact hasTwo_of_sweep w P hP hw hrun n hn (by omega)

/-- The full statement follows from the family of finite checks. -/
theorem conjecture_of_budgets (h : BudgetsPass) : Conjecture := by
  intro n
  constructor
  · intro hx
    by_cases hn : 8 < n
    · obtain ⟨p, hp⟩ := hasTwo_of_budgets h n hn
      exact absurd hp (hx p)
    · have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨
          n = 7 ∨ n = 8 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd (by decide) (hx 0)
      · exact Or.inr (Or.inl rfl)
      · exact absurd (by decide) (hx 0)
      · exact absurd (by decide) (hx 1)
      · exact absurd (by decide) (hx 0)
      · exact absurd (by decide) (hx 3)
      · exact absurd (by decide) (hx 0)
      · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact clean_digits (2^0) 1 (by decide) (by decide)
    · exact clean_digits (2^2) 2 (by decide) (by decide)
    · exact clean_digits (2^8) 6 (by decide) (by decide)

end Erdos406
