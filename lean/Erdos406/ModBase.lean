import Erdos406.Sparse
import Erdos406.Scale
import Erdos406.Period

/-!
The sparse search represents -2 modulo a power of three by the natural
number m - 2. These lemmas justify both digit multipliers, including the
inverse needed when a balanced digit is negative.
-/
namespace Erdos406.Sparse

theorem init_inv (k : Nat) (hk : 1 ≤ k) :
    let m := 3^k
    (m - 2) * ((m-1)/2) % m = 1 % m := by
  let m := 3^k
  have hmin : 3 ≤ m := Nat.le_self_pow (by omega) 3
  have hodd : m % 2 = 1 := odd3 k
  let i := (m-1)/2
  have em : m = 2 * i + 1 := by unfold i; omega
  have ei : i = (i-1) + 1 := by omega
  have eg : m - 2 = 2 * (i-1) + 1 := by omega
  change (m - 2) * i % m = 1 % m
  have heq : (m - 2) * i = 1 + m * (i-1) := by
    rw [eg, em]
    generalize i - 1 = j at *
    rw [ei]
    grind
  rw [heq, Nat.add_mul_mod_self_left]

theorem g_even (k n : Nat) (hk : 1 ≤ k) (hn : n % 2 = 0) :
    (3^k-2)^n % (3^k) = 2^n % (3^k) := by
  let m := 3^k
  have hmin : 3 ≤ m := Nat.le_self_pow (by omega) 3
  have hsq : (m-2)^2 % m = 2^2 % m := by
    have eq : (m-2)^2 + m*2 = 2^2 + m*(m-2) := by
      have e : m = (m-2) + 2 := by omega
      generalize m - 2 = j at *
      rw [e]
      grind
    rw [← Nat.add_mul_mod_self_left ((m-2)^2) m 2, eq, Nat.add_mul_mod_self_left]
  rw [show n = 2 * (n/2) by omega, Nat.pow_mul, Nat.pow_mul,
      Nat.pow_mod, hsq, ← Nat.pow_mod]

/-- Repeated cubing followed by exponentiation acts by multiplying the
exponent by the corresponding power of three. -/
theorem lifted_pow (m r x t : Nat) :
    (liftBy m r x)^t % m = x^(3^r*t) % m := by
  induction r generalizing x with
  | zero => simp [liftBy]
  | succ r ih =>
    rw [liftBy, ih, cubeMod, ← Nat.pow_mod,
        show x*x*x = x^3 by grind, ← Nat.pow_mul,
        Nat.pow_succ, Nat.mul_comm (3^r) 3, Nat.mul_assoc]

private theorem odd_g (k n : Nat) (hk : 1 ≤ k) (hn : n % 2 = 1) :
    ((3^k-2)^n + 2^n) % (3^k) = 0 := by
  have hmin : 3 ≤ 3^k := Nat.le_self_pow (by omega) 3
  have he : (n - 1) % 2 = 0 := by omega
  have e : n = (n-1) + 1 := by omega
  rw [e, Nat.pow_succ, Nat.pow_succ 2, ← Nat.mod_add_mod,
      Nat.mul_mod, g_even k (n-1) hk he, ← Nat.mul_mod, Nat.mod_add_mod,
      ← Nat.left_distrib, Nat.sub_add_cancel (by omega), Nat.mul_mod_left]

theorem order_g (r p : Nat) :
    let m := 3^(r+1+p)
    (liftBy m r (m-2))^(3^p) % m = 1 % m := by
  let m := 3^(r+1+p)
  let t := 3^(r+p)
  have h1 : (2^t + 1) % m = 0 := by
    have h := Erdos406.lift (r+p) 1 (by decide)
    rw [Nat.mul_one, show r+p+1 = r+1+p by omega] at h
    exact Nat.mod_eq_zero_of_dvd h
  have h2 : ((m-2)^t + 2^t) % m = 0 :=
    odd_g (r+1+p) t (by omega) (odd3 _)
  dsimp only
  rw [lifted_pow, ← Nat.pow_add]
  change (m-2)^t % m = 1 % m
  calc
    _ = ((m-2)^t + (2^t + 1)) % m := by rw [← Nat.add_mod_mod, h1, Nat.add_zero]
    _ = _ := by rw [← Nat.add_assoc, ← Nat.mod_add_mod, h2, Nat.zero_add]

theorem lifted_inv (k r : Nat) (hk : 1 ≤ k) :
    let m := 3^k
    liftBy m r (m-2) * liftBy m r ((m-1)/2) % m = 1 % m := by
  have h (m x : Nat) : liftBy m r x % m = x^(3^r) % m := by
    simpa using lifted_pow m r x 1
  dsimp only
  rw [Nat.mul_mod, h, h, ← Nat.mul_mod, ← Nat.mul_pow,
      Nat.pow_mod, init_inv k hk, ← Nat.pow_mod, Nat.one_pow]

end Erdos406.Sparse
