import Erdos406.Period
import Erdos406.Power

namespace Erdos406

/-- The exponent in the three-power family. -/
def triple (i j l : Nat) : Nat := 3^i + 3^j + 3^l - 1

theorem trit_period (x y k p : Nat) (h : x % (2 * 3^k) = y % (2 * 3^k))
    (hp : p ≤ k) : trit x p = trit y p := by
  unfold trit
  rw [← trit_mod_window _ _ _ hp, period _ _ _ h, trit_mod_window _ _ _ hp]

/-- The last index can always be capped at the digit cutoff j+25. -/
theorem cap (i j l p : Nat) (hp : p ≤ j+25) :
    trit (triple i j l) p = trit (triple i j (min l (j+25))) p := by
  rcases Nat.le_total l (j+25) with h | h
  · rw [Nat.min_eq_left h]
  rw [Nat.min_eq_right h]
  refine trit_period _ _ _ _ ?_ hp
  have pos : 1 ≤ 3 ^ i := Nat.pow_pos (by decide)
  have pos' := Nat.le_trans pos (Nat.le_add_right _ (3^j))
  unfold triple
  rw [Nat.sub_add_comm pos', Nat.sub_add_comm pos', Nat.add_mod,
      shift3 l (j+25) (j+25) h (Nat.le_refl _), ← Nat.add_mod]

/-- If the next index is sufficiently large, both higher terms are invisible. -/
theorem large_gap (i j l p : Nat) (h : i+7 ≤ j) (hj : j ≤ l) (hp : p ≤ i+7) :
    trit (triple i j l) p = trit (3^i - 1) p := by
  refine trit_period _ _ _ _ ?_ hp
  have pos : 1 ≤ 3 ^ i := Nat.pow_pos (by decide)
  unfold triple
  rw [Nat.add_assoc (3^i), Nat.sub_add_comm pos, Nat.add_mod,
      twins j l (i+7) h (Nat.le_trans h hj), Nat.add_zero, Nat.mod_mod]

end Erdos406
