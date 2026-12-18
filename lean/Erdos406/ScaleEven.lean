import Erdos406.Scale
import Erdos406.Power

namespace Erdos406

private theorem small_add_div (x a d : Nat) (h : x % d + a < d) :
    (x + a) / d = x / d := by
  have hd : 0 < d := by omega
  have he : x + a = x % d + a + d * (x / d) := by
    have := Nat.mod_add_div x d
    omega
  rw [he, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt h, Nat.zero_add]

/-- A fixed small power of two times an even power of 2^(3^r).
    In the indicated window, cubing the latter shifts the trits one place. -/
theorem even_step (a r t p : Nat) (ht : t % 2 = 0) (ha : 2^a < 3^(r+1))
    (hl : r+1 ≤ p) (hp : p ≤ 2*r+1) :
    trit (a + 3^(r+1)*t) (p+1) = trit (a + 3^r*t) p := by
  let x := 2^(a+3^(r+1)*t)
  let y := 2^(a+3^r*t)
  let c := 2^a
  have hlt : 3*c < 3^(r+2) := by
    rw [Nat.pow_succ 3 (r+1), Nat.mul_comm 3 c]
    exact Nat.mul_lt_mul_of_pos_right ha (by decide)
  have hx : x % 3^(r+2) = c := by
    unfold x c
    rw [Nat.pow_add, Nat.mul_mod, liftEven (r+1) t ht, Nat.mul_one, Nat.mod_mod,
        Nat.mod_eq_of_lt (by unfold c at hlt; omega)]
  have hdiv : (x + 2*c) / 3^(p+1) = x / 3^(p+1) := by
    have hs : (x + 2*c) / 3^(r+2) = x / 3^(r+2) :=
      small_add_div _ _ _ (by rw [hx]; omega)
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show r+2 ≤ p+1 by omega)
    rw [hk, Nat.pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hs]
  have eq : (x + 2*c) % 3^(p+2) = (3*y) % 3^(p+2) := by
    have hd : 3^(p+2) ∣ 3^(2*r+3) := Nat.pow_dvd_pow _ (by omega)
    have he := scaleEven r t ht
    have ex : x + 2*c = c * (2^(3^(r+1)*t) + 2) := by
      unfold x c
      rw [Nat.pow_add, Nat.mul_add, Nat.mul_comm 2 (2^a)]
    have ey : 3*y = c * (3 * 2^(3^r*t)) := by
      unfold y c
      rw [Nat.pow_add, Nat.mul_left_comm]
    rw [ex, ey, ← Nat.mod_mod_of_dvd _ hd,
        ← Nat.mod_mod_of_dvd (c * (3 * 2^(3^r*t))) hd,
        Nat.mul_mod c _ (3^(2*r+3)), he, ← Nat.mul_mod]
  change x / 3^(p+1) % 3 = y / 3^p % 3
  rw [← hdiv, ← trit_mod_window _ _ (p+1) (Nat.le_refl _), eq,
      trit_mod_window _ _ _ (Nat.le_refl _), Nat.pow_succ 3 p, Nat.mul_comm (3^p),
      Nat.mul_div_mul_left _ _ (by decide)]
end Erdos406
