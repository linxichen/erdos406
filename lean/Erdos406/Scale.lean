import Std

/-!
Cubing a power of two with a large power of three in its exponent.
All congruences use natural-number remainders, including the odd case.
-/
namespace Erdos406

private theorem cubeAt (r t : Nat) :
    2 ^ (3 ^ (r+1) * t) = (2 ^ (3 ^ r * t)) ^ 3 := by
  rw [← Nat.pow_mul, Nat.pow_succ 3 r]
  congr 1
  grind

private theorem smallTerms (r z : Nat) (hz : 3^(r+1) ∣ z) :
    3^(2*r+3) ∣ 3*z^2 ∧ 3^(2*r+3) ∣ z^3 := by
  have h3 : 3 ∣ z := Nat.dvd_trans (Nat.pow_one 3 ▸
    Nat.pow_dvd_pow 3 (show 1 ≤ r+1 by omega)) hz
  have hsq : 3^(r+1) * 3^(r+1) ∣ z^2 := by
    rw [Nat.pow_two]
    exact Nat.mul_dvd_mul hz hz
  rw [show 2*r+3 = 1 + (r+1 + (r+1)) by omega,
      Nat.pow_add, Nat.pow_add, Nat.pow_one]
  refine ⟨Nat.mul_dvd_mul_left _ hsq, ?_⟩
  rw [show z^3 = z * z^2 by grind]
  exact Nat.mul_dvd_mul h3 hsq

private theorem addMultiple (n m k : Nat) (hk : m ∣ k) :
    (n + k) % m = n % m := by
  obtain ⟨j, rfl⟩ := hk
  exact Nat.add_mul_mod_self_left n m j

private theorem cubeOdd (r x : Nat) (hx : 3^(r+1) ∣ x+1) :
    (x^3 + 1) % 3^(2*r+3) = (3*(x+1)) % 3^(2*r+3) := by
  obtain ⟨h2, h3⟩ := smallTerms r (x+1) hx
  rw [← addMultiple (x^3 + 1) _ _ h2, ← addMultiple (3*(x+1)) _ _ h3]
  congr 1
  grind

theorem lift (r t : Nat) (ht : t % 2 = 1) : 3^(r+1) ∣ 2 ^ (3 ^ r * t) + 1 := by
  induction r with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul, Nat.pow_one]
    apply Nat.dvd_of_mod_eq_zero
    rw [show t = 2 * (t/2) + 1 by omega, Nat.pow_succ, Nat.pow_mul,
        Nat.add_mod, Nat.mul_mod, Nat.pow_mod (2^2) _ 3]
    change (1 ^ (t/2) % 3 * (2 % 3) % 3 + 1 % 3) % 3 = 0
    rw [Nat.one_pow]
  | succ r ih =>
    rw [cubeAt]
    have hd : 3^(r+2) ∣ 3^(2*r+3) := Nat.pow_dvd_pow 3 (by omega)
    apply Nat.dvd_of_mod_eq_zero
    rw [← Nat.mod_mod_of_dvd _ hd, cubeOdd _ _ ih, Nat.mod_mod_of_dvd _ hd,
        Nat.pow_succ 3 (r+1), Nat.mul_comm 3 (2^(3^r*t)+1)]
    exact Nat.mod_eq_zero_of_dvd (Nat.mul_dvd_mul_right ih 3)

theorem scale (r t : Nat) (ht : t % 2 = 1) :
    (2 ^ (3 ^ (r+1) * t) + 1) % 3 ^ (2*r+3) =
    (3 * (2 ^ (3 ^ r * t) + 1)) % 3 ^ (2*r+3) := by
  rw [cubeAt]
  exact cubeOdd r _ (lift r t ht)

theorem liftEven (r t : Nat) (ht : t % 2 = 0) :
    2 ^ (3 ^ r * t) % 3 ^ (r+1) = 1 := by
  have ho := lift r 1 (by decide)
  rw [Nat.mul_one] at ho
  let x := 2 ^ (3 ^ r)
  have hl : 1 < 3 ^ (r+1) := by
    have h := Nat.le_self_pow (show r+1 ≠ 0 by omega) 3
    omega
  have hsq : x^2 % 3^(r+1) = 1 := by
    rw [← addMultiple (x^2) _ _ ho]
    rw [show x^2 + (2 ^ (3 ^ r) + 1) = 1 + (x+1)*x by unfold x; grind]
    exact (addMultiple 1 _ _ (Nat.dvd_trans ho (Nat.dvd_mul_right _ x))).trans (Nat.mod_eq_of_lt hl)
  rw [show t = 2 * (t/2) by omega, ← Nat.mul_assoc, Nat.pow_mul, Nat.pow_mul]
  rw [Nat.pow_mod (x^2) _ _, hsq, Nat.one_pow, Nat.mod_eq_of_lt hl]

theorem scaleEven (r t : Nat) (ht : t % 2 = 0) :
    (2 ^ (3 ^ (r+1) * t) + 2) % 3 ^ (2*r+3) =
    (3 * 2 ^ (3 ^ r * t)) % 3 ^ (2*r+3) := by
  rw [cubeAt]
  let x := 2 ^ (3 ^ r * t)
  let z := 3^(r+1) * (x / 3^(r+1))
  have hx : x = 1 + z := by
    rw [← Nat.mod_add_div x (3^(r+1)), liftEven r t ht]
  obtain ⟨h2,h3⟩ := smallTerms r z (Nat.dvd_mul_right _ _)
  rw [show x^3 + 2 = 3*x + (3*z^2 + z^3) by rw [hx]; grind]
  exact addMultiple _ _ _ (Nat.dvd_add h2 h3)

end Erdos406
