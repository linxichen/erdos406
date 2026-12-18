import Std

namespace Erdos406

/-- Cubing raises the known power of three in the modulus by one. -/
private theorem period_exact (k : Nat) :
    ∃ w : Nat, 2 ^ (2 * 3 ^ k) = 1 + 3 ^ (k + 1) * w := by
  induction k with
  | zero => exact ⟨1, rfl⟩
  | succ k ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨w + 3 ^ (k + 1) * w ^ 2 + 3 ^ k * 3 ^ (k + 1) * w ^ 3, ?_⟩
    rw [Nat.pow_succ 3 k, ← Nat.mul_assoc, Nat.pow_mul, hw]
    simp only [Nat.pow_succ 3]
    grind

private theorem reduce_exp (x k : Nat) :
    2 ^ x % 3 ^ (k + 1) = 2 ^ (x % (2 * 3 ^ k)) % 3 ^ (k + 1) := by
  obtain ⟨w, hw⟩ := period_exact k
  let d := 2 * 3 ^ k
  let m := 3 ^ (k + 1)
  have h : 2 ^ d % m = 1 % m := by
    change 2 ^ (2 * 3 ^ k) % m = 1 % m
    rw [hw]
    exact Nat.add_mul_mod_self_left 1 m w
  have h' : (2 ^ d) ^ (x / d) % m = 1 % m := by
    rw [Nat.pow_mod, h, ← Nat.pow_mod, Nat.one_pow]
  calc
    _ = 2 ^ (x % d + d * (x / d)) % m := by rw [Nat.mod_add_div]
    _ = (2 ^ (x % d) * 1) % m := by
      rw [Nat.pow_add, Nat.pow_mul, Nat.mul_mod, h', ← Nat.mul_mod]
    _ = _ := by rw [Nat.mul_one]

/-- Matching exponent residues force the same low k+1 ternary digits. -/
theorem period (x y k : Nat) (h : x % (2 * 3 ^ k) = y % (2 * 3 ^ k)) :
    2 ^ x % (3 ^ (k + 1)) = 2 ^ y % (3 ^ (k + 1)) := by
  rw [reduce_exp x k, reduce_exp y k, h]

theorem odd3 (i : Nat) : 3 ^ i % 2 = 1 := by
  rw [Nat.pow_mod]
  change 1 ^ i % 2 = 1
  rw [Nat.one_pow]

private theorem residue3 (a k : Nat) (ha : k ≤ a) :
    3 ^ a % (2 * 3 ^ k) = 3 ^ k := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [Nat.add_comm k, Nat.pow_add, Nat.mul_mod_mul_right, odd3, Nat.one_mul]

theorem shift3 (a b k : Nat) (ha : k ≤ a) (hb : k ≤ b) :
    3 ^ a % (2 * 3 ^ k) = 3 ^ b % (2 * 3 ^ k) := by
  rw [residue3 a k ha, residue3 b k hb]

theorem twins (j l k : Nat) (hj : k ≤ j) (hl : k ≤ l) :
    (3 ^ j + 3 ^ l) % (2 * 3 ^ k) = 0 := by
  rw [Nat.add_mod, residue3 j k hj, residue3 l k hl, ← Nat.two_mul, Nat.mod_self]

end Erdos406
