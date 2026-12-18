import Std

namespace Erdos406

private theorem mod_pow_mod (x e m : Nat) : (x % m)^e % m = x^e % m := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod_mod, ← Nat.mod_mul_mod, ih, Nat.mod_mul_mod]

/-- Radix-64 powering with explicit structural fuel so that the kernel can compute it. -/
def pow2loop (n m : Nat) : Nat → Nat
  | 0 => 1 % m
  | fuel + 1 =>
    if n = 0 then 1 % m else
      let x := pow2loop (n / 64) m fuel
      (x ^ 64 % m * 2 ^ (n % 64)) % m

theorem pow2loop_eq (n m fuel : Nat) (h : n ≤ fuel) :
    pow2loop n m fuel = 2 ^ n % m := by
  induction fuel generalizing n with
  | zero => rw [show n = 0 by omega]; rfl
  | succ fuel ih =>
    rw [pow2loop]
    split
    · subst n; rfl
    · simp only [ih (n / 64) (by omega), mod_pow_mod, Nat.mod_mul_mod, ← Nat.pow_mul, ← Nat.pow_add]
      rw [show n / 64 * 64 + n % 64 = n by omega]

def pow2mod (n m : Nat) : Nat := pow2loop n m n

theorem pow2mod_eq (n m : Nat) : pow2mod n m = 2 ^ n % m :=
  pow2loop_eq n m n (Nat.le_refl _)

/-- The trit at position p of 2^n, with the units trit numbered 0. -/
def trit (n p : Nat) : Nat := (2 ^ n / 3 ^ p) % 3

/-- A computational version of trit. -/
def digit (n p : Nat) : Nat := pow2mod n (3 ^ (p+1)) / 3 ^ p

theorem digit_eq (n p : Nat) : digit n p = trit n p := by
  unfold digit trit
  rw [pow2mod_eq, Nat.pow_succ, Nat.mod_mul_right_div_self]

/-- Scan the lowest k+1 trits of x. -/
def scanTwo (x k : Nat) : Bool :=
  match k with
  | 0 => x % 3 == 2
  | k+1 => x % 3 == 2 || scanTwo (x / 3) k

theorem scanTwo_iff (x k : Nat) :
    scanTwo x k = true ↔ ∃ p ≤ k, x / 3 ^ p % 3 = 2 := by
  induction k generalizing x with
  | zero => simp [scanTwo]
  | succ k ih =>
    rw [scanTwo, Bool.or_eq_true, beq_iff_eq, ih]
    constructor
    · rintro (h | ⟨p, hp, h⟩)
      · exact ⟨0, Nat.zero_le _, by simpa using h⟩
      · exact ⟨p+1, Nat.succ_le_succ hp, by
          rwa [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]⟩
    · rintro ⟨p, hp, h⟩
      cases p with
      | zero => exact Or.inl (by simpa using h)
      | succ p =>
        rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul] at h
        exact Or.inr ⟨p, Nat.le_of_succ_le_succ hp, h⟩

/-- Test the whole window using one modular exponentiation. -/
def hasTwo (n k : Nat) : Bool := scanTwo (pow2mod n (3 ^ (k + 1))) k

theorem trit_mod_window (x p k : Nat) (hp : p ≤ k) :
    x % (3 ^ (k+1)) / 3 ^ p % 3 = x / 3 ^ p % 3 := by
  have h : 3 ^ p * 3 ∣ 3 ^ (k+1) := by
    rw [← Nat.pow_succ]
    exact Nat.pow_dvd_pow 3 (Nat.succ_le_succ hp)
  rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ h, Nat.mod_mul_right_div_self]

theorem hasTwo_iff (n k : Nat) : hasTwo n k = true ↔ ∃ p ≤ k, trit n p = 2 := by
  rw [hasTwo, pow2mod_eq, scanTwo_iff]
  constructor <;> rintro ⟨p, hp, h⟩
  · rw [trit_mod_window _ _ _ hp] at h
    exact ⟨p, hp, h⟩
  · exact ⟨p, hp, by rw [trit_mod_window _ _ _ hp]; exact h⟩

end Erdos406
