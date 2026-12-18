import Erdos406.Power
import Erdos406.ScaleOdd
import Erdos406.Period
import Erdos406.Weights

namespace Erdos406

/-- The first digit 2 in the ternary expansion of 2^n occurs at position k. -/
def FirstAt (n k : Nat) : Prop := trit n k = 2 ∧ ∀ p < k, trit n p ≠ 2

/-- The computation checks the chosen digit and the entire preceding window. -/
theorem firstAt_of_checks {n k : Nat}
    (h : digit n k = 2 ∧ hasTwo n (k-1) = false) : FirstAt n k := by
  refine ⟨(digit_eq n k) ▸ h.1, ?_⟩
  intro p hp h2
  have he := (hasTwo_iff n (k-1)).mpr ⟨p, by omega, h2⟩
  rw [h.2] at he
  contradiction

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

/-- This triple attains the proposed upper bound 23 + 25. -/
theorem sharpWitness : FirstAt (3^20 + 3^23 + 3^29 - 1) 48 :=
  firstAt_of_checks (by decide +kernel)

def balancedN : Nat :=
  41567234156768633432403549215517500658827554477393334193336018987683622

def ordinaryN : Nat :=
  1277269997565078575217245723172936699899148019351901860397987970

theorem balancedFirst : FirstAt balancedN (40 + 148) :=
  firstAt_of_checks (by decide +kernel)

theorem ordinaryFirst : FirstAt ordinaryN (26 + 122) :=
  firstAt_of_checks (by decide +kernel)

/-- Any uniform bound using the middle index must allow at least 25 more places. -/
theorem sharpLowerBound (C : Nat)
    (h : ∀ i j l : Nat, i ≤ j → j ≤ l → 8 < 3^i + 3^j + 3^l - 1 →
      ∃ p ≤ j + C, trit (3^i + 3^j + 3^l - 1) p = 2) :
    25 ≤ C := by
  obtain ⟨p, hle, hhit⟩ := h 20 23 29 (by decide) (by decide) (by decide +kernel)
  have hge : ¬p < 48 := fun hp => sharpWitness.2 p hp hhit
  omega

/-- No truncating subtraction is needed for the signed representation. -/
theorem balancedRepresentation :
    balancedN + (3^40 + 3^42 + 3^47 + 3^57 + 3^65 + 3^96 + 3^116 + 3^142)
      = 3^51 + 3^72 + 3^90 + 3^110 + 3^111 + 3^140 + 3^144 + 3^148 := by
  decide +kernel

theorem ordinaryRepresentation :
    ordinaryN = 3^26 + 3^26 + 3^27 + 3^28 + 3^39 + 3^40 + 3^43 + 3^48 +
                3^75 + 3^86 + 3^94 + 3^100 + 3^104 + 3^113 + 3^113 +
                3^127 + 3^131 + 3^132 := by
  decide +kernel

theorem balancedValuation :
    8 < balancedN ∧ balancedN % 2 = 0 ∧
    3^40 ∣ balancedN ∧ ¬ 3^41 ∣ balancedN := by decide +kernel

theorem ordinaryValuation :
    8 < ordinaryN ∧ ordinaryN % 2 = 0 ∧
    3^26 ∣ ordinaryN ∧ ¬ 3^27 ∣ ordinaryN := by decide +kernel

/-- A digit 2 carries one unit into the next place in balanced ternary.
    In ordinary ternary there is no carry, and the cost is the digit itself. -/
private def costLoop (balanced : Bool) (n : Nat) : Nat → Nat
  | 0 => 0
  | fuel + 1 =>
    if n = 0 then 0 else
      let digitCost := if balanced then (if n % 3 = 0 then 0 else 1) else n % 3
      let rest := if balanced then (n+1)/3 else n/3
      digitCost + costLoop balanced rest fuel

/-- Agreement with the exact functions used by the general weight lemmas. -/
private theorem costLoop_ok (b : Bool) (n fuel : Nat) (h : n ≤ fuel) :
    costLoop b n fuel = if b then Weights.balanced n else Weights.ordinary n := by
  induction fuel generalizing n with
  | zero => rw [show n = 0 by omega]; simp [costLoop]
  | succ fuel ih =>
    by_cases hn : n = 0
    · subst n; simp [costLoop]
    rw [costLoop, if_neg hn]
    cases b with
    | false =>
      rw [Weights.ordinary_step]
      simp only [Bool.false_eq_true, if_false]
      exact congrArg (n%3 + ·) (ih (n/3) (by omega))
    | true =>
      rw [Weights.balanced_step]
      simp only [if_true]
      exact congrArg ((if n % 3 = 0 then 0 else 1) + ·) (ih ((n+1)/3) (by omega))

theorem balancedWeight16 : Weights.balanced balancedN = 16 :=
  (costLoop_ok true balancedN balancedN (Nat.le_refl _)).symm.trans (by decide +kernel)

theorem ordinarySum18 : Weights.ordinary ordinaryN = 18 :=
  (costLoop_ok false ordinaryN ordinaryN (Nat.le_refl _)).symm.trans (by decide +kernel)

/-- Specialize any proposed offset to the center 0, the only one needed
    for our two lower bounds. The divisibility conditions say v₃(n) = r. -/
def ZeroCenterBound (weight : Nat → Nat) (budget C : Nat) : Prop :=
  ∀ n r : Nat, 8 < n → n % 2 = 0 → n % 27 = 0 →
    3^r ∣ n → ¬ 3^(r+1) ∣ n → weight n ≤ budget →
      ∃ p ≤ r + C, trit n p = 2

theorem balancedOffsetLowerBound (C : Nat)
    (h : ZeroCenterBound Weights.balanced 16 C) : 148 ≤ C := by
  obtain ⟨hn, he, hd, hnd⟩ := balancedValuation
  obtain ⟨p, hp, h2⟩ := h balancedN 40 hn he (by decide +kernel) hd hnd (Nat.le_of_eq balancedWeight16)
  have hge : ¬ p < 40 + 148 := fun hl => balancedFirst.2 p hl h2
  exact Nat.le_of_add_le_add_left (Nat.le_trans (Nat.le_of_not_gt hge) hp)

theorem ordinaryOffsetLowerBound (C : Nat)
    (h : ZeroCenterBound Weights.ordinary 18 C) : 122 ≤ C := by
  obtain ⟨hn, he, hd, hnd⟩ := ordinaryValuation
  obtain ⟨p, hp, h2⟩ := h ordinaryN 26 hn he (by decide +kernel) hd hnd (Nat.le_of_eq ordinarySum18)
  have hge : ¬ p < 26 + 122 := fun hl => ordinaryFirst.2 p hl h2
  exact Nat.le_of_add_le_add_left (Nat.le_trans (Nat.le_of_not_gt hge) hp)

/-- The first member of the single-power family after the exceptions. -/
theorem singleThree : FirstAt (3^3 - 1) 10 :=
  firstAt_of_checks (by decide +kernel)

/-- Exact first occurrence for the entire unbounded family n = 3^i − 1, i ≥ 4. -/
theorem singleFirst (i : Nat) (hi : 4 ≤ i) : FirstAt (3^i - 1) (i+5) := by
  induction hi with
  | refl => exact firstAt_of_checks (by decide +kernel)
  | @step i hi ih =>
    have h4 : 4 ≤ i := hi
    have step (p : Nat) (hp : p ≤ 2*i+1) :
        trit (3^(i+1)-1) (p+1) = trit (3^i-1) p := by
      simpa using odd_step i 1 p (by decide) hp
    constructor
    · rw [show i+1+5=i+5+1 by omega, step (i+5) (by omega)]
      exact ih.1
    · intro p hp
      cases p with
      | zero =>
        have h := odd3 (i+1)
        have hl := liftEven 0 (3^(i+1) - 1) (by omega)
        rw [Nat.pow_zero, Nat.one_mul, Nat.zero_add, Nat.pow_one] at hl
        rw [trit, Nat.pow_zero, Nat.div_one, hl]
        decide
      | succ p =>
        rw [step p (by omega)]
        exact ih.2 p (by omega)

end Erdos406
