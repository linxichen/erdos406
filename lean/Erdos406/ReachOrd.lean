import Erdos406.Sparse
import Erdos406.Weights

namespace Erdos406.Sparse

private theorem ordinary_cube_pow (m u k : Nat) :
    cubeMod m u ^ k % m = u ^ (3 * k) % m := by
  rw [Nat.pow_mul, Nat.pow_mod (u ^ 3)]
  simp only [cubeMod, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]

private theorem ordinary_cube_square (m u : Nat) :
    cubeMod m (u * u % m) = cubeMod m u * cubeMod m u % m := by
  have h (x : Nat) : cubeMod m x = x ^ 3 % m := by
    simp only [cubeMod, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  rw [h, ← Nat.pow_mod, h, Nat.mod_mul_mod, Nat.mul_mod_mod]
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]

private theorem ordinary_split (m y u k d t : Nat) (ht : t = d + 3 * k) :
    y * u ^ t % m = (y * u ^ d % m) * cubeMod m u ^ k % m := by
  rw [ht, Nat.pow_add, ← Nat.mul_assoc, Nat.mod_mul_mod,
    ← Nat.mul_mod_mod _ (cubeMod m u ^ k), ordinary_cube_pow, Nat.mul_mod_mod]

/-- Ordinary digits of t define an allowed path. Borrowing at the first
digit charges the digit sum of t - 1. The order hypothesis covers the
unread high digits even when the length of t exceeds p. -/
theorem ordinary_reaches (m p d u t w y : Nat) (z b : Bool)
    (hz : z = true ∨ t % 3 ≠ 0) (hb : b = true → t % 3 ≠ 0)
    (hcost : Weights.ordinary (if b then t-1 else t) ≤ w)
    (hpow : u ^ (3 ^ p) % m = 1 % m) (hy : y < m) :
    Reaches m (buildFrames m .ordinary p d u (u*u%m) z b) w y (y * u^t % m) := by
  induction p generalizing d u t w y z b with
  | zero =>
    rw [Nat.pow_zero, Nat.pow_one] at hpow
    rw [buildFrames, ← Nat.mul_mod_mod, Nat.pow_mod, hpow, ← Nat.pow_mod,
      Nat.one_pow, Nat.mul_mod_mod, Nat.mul_one, Nat.mod_eq_of_lt hy]
    exact Reaches.done
  | succ p ih =>
    have hnext : cubeMod m u ^ (3 ^ p) % m = 1 % m := by
      rw [ordinary_cube_pow, Nat.mul_comm, ← Nat.pow_succ, hpow]
    rw [buildFrames, ordinary_cube_square]
    have hm : 0 < m := by omega
    have hcases : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases hcases with ht|ht|ht
    · have hb' : b = false := by
        cases b
        · rfl
        · exact False.elim (hb rfl ht)
      rw [ordinary_split m y u (t / 3) 0 t (by omega), Nat.pow_zero,
        Nat.mul_one, Nat.mod_eq_of_lt hy]
      refine Reaches.zero (hz.resolve_right (by omega)) ?_
      apply ih _ _ _ _ _ _ _ (Or.inl rfl) (by simp) _ hnext hy
      simp only [hb', Bool.false_eq_true, ↓reduceIte] at hcost ⊢
      rwa [Weights.ordinary_step, ht, Nat.zero_add] at hcost
    · have c : (if b then 0 else 1) + Weights.ordinary (t / 3) ≤ w := by
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcost ⊢
        · rwa [Weights.ordinary_step, ht] at hcost
        · rwa [Weights.ordinary_step, show (t-1)%3 = 0 by omega,
            show (t-1)/3 = t/3 by omega] at hcost
      rw [ordinary_split m y u (t / 3) 1 t (by omega), Nat.pow_one]
      refine Reaches.one ?_ ?_
      · change (if b then 0 else 1) ≤ w
        omega
      · apply ih _ _ _ _ _ _ _ (Or.inl rfl) (by simp) _ hnext (Nat.mod_lt _ hm)
        change Weights.ordinary (t / 3) ≤ w - (if b then 0 else 1)
        omega
    · have c : (if b then 1 else 2) + Weights.ordinary (t / 3) ≤ w := by
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hcost ⊢
        · rwa [Weights.ordinary_step, ht] at hcost
        · rwa [Weights.ordinary_step, show (t-1)%3 = 1 by omega,
            show (t-1)/3 = t/3 by omega] at hcost
      rw [ordinary_split m y u (t / 3) 2 t (by omega), Nat.pow_two,
        ← Nat.mul_mod_mod y (u * u) m]
      refine Reaches.other ?_ ?_
      · change (if b then 1 else 2) ≤ w
        omega
      · apply ih _ _ _ _ _ _ _ (Or.inl rfl) (by simp) _ hnext (Nat.mod_lt _ hm)
        change Weights.ordinary (t / 3) ≤ w - (if b then 1 else 2)
        omega

end Erdos406.Sparse
