import Erdos406.Sparse
import Erdos406.Weights

namespace Erdos406.Sparse

private theorem cubeEq (m u : Nat) : cubeMod m u = u ^ 3 % m := by
  simp only [cubeMod, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]

private theorem cubeInv (m u v : Nat) (h : u * v % m = 1 % m) :
    cubeMod m u * cubeMod m v % m = 1 % m := by
  rw [cubeEq, cubeEq, ← Nat.mul_mod, ← Nat.mul_pow, Nat.pow_mod, h,
    ← Nat.pow_mod, Nat.one_pow]

private theorem cubeStep (m u q : Nat) :
    cubeMod m u ^ q % m = u ^ (3 * q) % m := by
  rw [cubeEq, ← Nat.pow_mod, ← Nat.pow_mul]

private theorem cubeOrder (m u p : Nat) (h : u ^ (3 ^ (p+1)) % m = 1 % m) :
    cubeMod m u ^ (3 ^ p) % m = 1 % m := by
  rw [cubeStep, Nat.mul_comm, ← Nat.pow_succ, h]

private theorem mulEq (m y a b : Nat) (h : a % m = b % m) :
    y * a % m = y * b % m := by
  rw [Nat.mul_mod, h, ← Nat.mul_mod]

private theorem inverseStep (m u v t : Nat) (hinv : u * v % m = 1 % m) :
    v * u ^ (t + 1) % m = u ^ t % m := by
  rw [Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm v, Nat.mul_mod, hinv,
    ← Nat.mul_mod, Nat.mul_one]

/-- The balanced representation of t produces a legal path to y times u^t.
The order hypothesis makes all digits beyond the window irrelevant. -/
theorem balanced_reaches (m p d u v t w y : Nat) (z : Bool)
    (hz : z = true ∨ t % 3 ≠ 0) (hcost : Weights.balanced t ≤ w)
    (hinv : u * v % m = 1 % m) (hpow : u ^ (3 ^ p) % m = 1 % m)
    (hy : y < m) :
    Reaches m (buildFrames m .balanced p d u v z false) w y (y * u^t % m) := by
  induction p generalizing d u v t w y z with
  | zero =>
    rw [Nat.pow_zero, Nat.pow_one] at hpow
    have h : u ^ t % m = 1 % m := by
      rw [Nat.pow_mod, hpow, ← Nat.pow_mod, Nat.one_pow]
    rw [mulEq _ _ _ _ h, Nat.mul_one, Nat.mod_eq_of_lt hy, buildFrames]
    exact .done
  | succ p ih =>
    let q := (t+1)/3
    have hq : Weights.balanced q ≤ w := by
      rw [Weights.balanced_step t] at hcost
      unfold q
      omega
    have next := ih (d*3) (cubeMod m u) (cubeMod m v) q
    have hv := cubeInv m u v hinv
    have ho := cubeOrder m u p hpow
    rw [buildFrames]
    by_cases h0 : t % 3 = 0
    · have he : 3*q = t := by unfold q; omega
      have hp := next w y true (.inl rfl) hq hv ho hy
      rw [mulEq _ _ _ _ (cubeStep m u q), he] at hp
      exact .zero (hz.resolve_right (fun h => h h0)) hp
    · have hw : 1 + Weights.balanced q ≤ w := by
        rw [Weights.balanced_step t, if_neg h0] at hcost
        exact hcost
      have hm : 0 < m := by omega
      by_cases h1 : t % 3 = 1
      · have he : (3*q).succ = t := by unfold q; omega
        have hp := next (w-1) (y*u%m) true (.inl rfl) (by omega) hv ho (Nat.mod_lt _ hm)
        rw [mulEq _ _ _ _ (cubeStep m u q), Nat.mod_mul_mod, Nat.mul_assoc,
          Nat.mul_comm u, ← Nat.pow_succ, he] at hp
        exact .one (show 1 ≤ w by omega) hp
      · have he : 3*q = t+1 := by unfold q; omega
        have hp := next (w-1) (y*v%m) true (.inl rfl) (by omega) hv ho (Nat.mod_lt _ hm)
        rw [mulEq _ _ _ _ (cubeStep m u q), he, Nat.mod_mul_mod, Nat.mul_assoc,
          mulEq _ _ _ _ (inverseStep m u v t hinv)] at hp
        exact .other (show 1 ≤ w by omega) hp

end Erdos406.Sparse
