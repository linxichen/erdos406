import Std

/-!
# A sharp ternary-digit theorem for three powers of three minus one

Standalone Lean 4.24.0 source. To check, run lean Erdos406Triple.lean.
No project imports or native computation are required. The main statements
and axiom audit are at the end. See the accompanying project for the
two separate sparse search reductions.

The argument follows the modular lifting approach of P. Ullberg and M. Audric.
The comparison target is the three-power problem in Y. Yu, aiXiv 2612.02173.
-/

-- Power
section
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
end

-- Period
section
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
end

-- Shift
section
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
end

-- Scale
section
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
end

-- ScaleOdd
section
namespace Erdos406

/-- Multiplication by 2 is invertible modulo odd m. -/
private theorem cancelDoublePlusOne (x y m : Nat) (hm : m % 2 = 1)
    (h : (2*x+1)%m = (2*y+1)%m) : x%m = y%m := by
  have double : (2*x)%m = (2*y)%m := by
    have ha := congrArg (fun z => (z + (m-1)) % m) h
    dsimp only at ha
    rw [Nat.mod_add_mod, Nat.mod_add_mod, Nat.add_assoc, Nat.add_assoc (2*y),
        show 1+(m-1)=m by omega, Nat.add_mod_right, Nat.add_mod_right] at ha
    exact ha
  let inv := m/2 + 1
  have hi : inv * 2 = m + 1 := by unfold inv; omega
  have undo (z : Nat) : inv * (2*z % m) % m = z % m := by
    rw [Nat.mul_mod_mod, ← Nat.mul_assoc, hi, Nat.add_mul, Nat.one_mul, Nat.mul_add_mod]
  rw [← undo x, ← undo y, double]

private theorem powerPred (r t : Nat) (ht : 0 < t) :
    2 ^ (3 ^ r * t) = 2 * 2 ^ (3 ^ r * t - 1) := by
  have h : 1 ≤ 3^r*t := Nat.mul_pos (Nat.pow_pos (by decide)) ht
  rw [Nat.mul_comm 2 _, ← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel h]

/-- Increasing r shifts all digits in the specified window one place left. -/
theorem odd_step (r t p : Nat) (ht : t % 2 = 1) (hp : p ≤ 2*r+1) :
    trit (3^(r+1)*t - 1) (p+1) = trit (3^r*t - 1) p := by
  have hd : 3 ^ (p+2) ∣ 3 ^ (2*r+3) := Nat.pow_dvd_pow 3 (by omega)
  have h := congrArg (fun z => z % 3^(p+2)) (scale r t ht)
  dsimp only at h
  rw [Nat.mod_mod_of_dvd _ hd, Nat.mod_mod_of_dvd _ hd,
      powerPred (r+1) t (by omega), powerPred r t (by omega)] at h
  have hm : 3^(p+2) % 2 = 1 := by
    rw [Nat.pow_mod]
    change 1^(p+2) % 2 = 1
    rw [Nat.one_pow]
  let x := 2 ^ (3^(r+1)*t - 1)
  let y := 2 ^ (3^r*t - 1)
  have shift : x % 3^(p+2) = (3*y+1) % 3^(p+2) := by
    apply cancelDoublePlusOne x (3*y+1) _ hm
    rw [show 2*(3*y+1)+1 = 3*(2*y+1) by grind]
    exact h
  change x / 3^(p+1) % 3 = y / 3^p % 3
  rw [← trit_mod_window x (p+1) (p+1) (Nat.le_refl _), shift,
      trit_mod_window _ (p+1) (p+1) (Nat.le_refl _), Nat.pow_succ,
      Nat.mul_comm (3^p) 3, ← Nat.div_div_eq_div_mul, Nat.mul_add_div (by decide : 3 > 0)]
  rfl

end Erdos406
end

-- ScaleEven
section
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
end

-- Weights
section
/-!
# Term counts for the two sparse exponent tests

The consequences of the two budget tests below are conditional. The parity,
normalization, and representation lemmas have no search assumptions.
-/

namespace Erdos406.Weights

/-- Count nonzero balanced digits. A remainder of 2 is represented by −1
and a carry to the next digit. -/
def balanced (n : Nat) : Nat :=
  if n = 0 then 0
  else (if n % 3 = 0 then 0 else 1) + balanced ((n + 1) / 3)
termination_by n
decreasing_by omega

/-- Sum the ordinary ternary digits, counting each 2 twice. -/
def ordinary (n : Nat) : Nat :=
  if n = 0 then 0 else n % 3 + ordinary (n / 3)
termination_by n
decreasing_by omega

@[simp] theorem balanced_zero : balanced 0 = 0 := by rw [balanced]; simp
@[simp] theorem ordinary_zero : ordinary 0 = 0 := by rw [ordinary]; simp

theorem balanced_step (n : Nat) :
    balanced n = (if n % 3 = 0 then 0 else 1) + balanced ((n + 1) / 3) := by
  by_cases hn : n = 0
  · subst n; simp
  · rw [balanced, if_neg hn]

theorem ordinary_step (n : Nat) :
    ordinary n = n % 3 + ordinary (n / 3) := by
  by_cases hn : n = 0
  · subst n; simp
  · rw [ordinary, if_neg hn]

theorem balanced_parity (n : Nat) : balanced n % 2 = n % 2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n; simp
    have hk := ih ((n+1)/3) (by omega)
    rw [balanced_step n]
    have hr : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hr with h|h|h <;> rw [h] <;> simp <;> omega

theorem ordinary_parity (n : Nat) : ordinary n % 2 = n % 2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n; simp
    have hk := ih (n/3) (by omega)
    rw [ordinary_step n]
    omega

theorem balanced_succ (n : Nat) :
    balanced (n+1) ≤ balanced n + 1 ∧ balanced n ≤ balanced (n+1) + 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n; rw [balanced_step 1]; simp
    have hk := ih ((n+1)/3) (by omega)
    rw [balanced_step (n+1), balanced_step n]
    by_cases eq : (n+1+1)/3 = (n+1)/3
    · rw [eq]; split <;> split <;> omega
    · have h : (n+1+1)/3 = (n+1)/3+1 := by omega
      rw [h]; split <;> split <;> omega

theorem ordinary_succ (n : Nat) :
    ordinary (n+1) ≤ ordinary n + 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n; rw [ordinary_step 1]; simp
    have hk := ih (n/3) (by omega)
    rw [ordinary_step (n+1), ordinary_step n]
    by_cases eq : (n+1)/3 = n/3
    · rw [eq]; omega
    · have h : (n+1)/3 = n/3+1 := by omega
      rw [h]; omega

/-- Adding one power of three changes the balanced weight by at most one,
in either direction. -/
theorem balanced_add_pow (n i : Nat) :
    balanced (n + 3^i) ≤ balanced n + 1 ∧ balanced n ≤ balanced (n + 3^i) + 1 := by
  induction i generalizing n with
  | zero => simpa using balanced_succ n
  | succ i ih =>
    rw [Nat.pow_succ, balanced_step (n + 3^i * 3), balanced_step n]
    have hm : (n + 3^i * 3) % 3 = n % 3 := by omega
    have hd : (n + 3^i * 3 + 1) / 3 = (n+1)/3 + 3^i := by omega
    rw [hm,hd]
    have h := ih ((n+1)/3)
    omega

theorem ordinary_add_pow (n i : Nat) :
    ordinary (n + 3^i) ≤ ordinary n + 1 := by
  induction i generalizing n with
  | zero => simpa using ordinary_succ n
  | succ i ih =>
    rw [Nat.pow_succ, ordinary_step (n + 3^i * 3), ordinary_step n]
    have hm : (n + 3^i * 3) % 3 = n % 3 := by omega
    have hd : (n + 3^i * 3) / 3 = n/3 + 3^i := by omega
    rw [hm,hd]
    have h := ih (n/3)
    omega

/-- List entries are exponents and may repeat. -/
def powSum : List Nat → Nat
  | [] => 0
  | i :: tail => powSum tail + 3^i

theorem balanced_add_sum (n : Nat) (l : List Nat) :
    balanced (n + powSum l) ≤ balanced n + l.length ∧
    balanced n ≤ balanced (n + powSum l) + l.length := by
  induction l with
  | nil => simp [powSum]
  | cons i tail ih =>
    rw [powSum, ← Nat.add_assoc, List.length_cons]
    have h := balanced_add_pow (n + powSum tail) i
    omega

/-- The equality avoids truncated subtraction on the naturals.
All negative terms can be moved to the left before applying this lemma. -/
theorem balanced_le_signed_count (n : Nat) (pos neg : List Nat)
    (h : n + powSum neg = powSum pos) :
    balanced n ≤ pos.length + neg.length := by
  have hp : balanced (powSum pos) ≤ pos.length := by
    simpa using (balanced_add_sum 0 pos).1
  have hn := (balanced_add_sum n neg).2
  rw [h] at hn
  omega

theorem ordinary_le_count (pos : List Nat) :
    ordinary (powSum pos) ≤ pos.length := by
  induction pos with
  | nil => simp [powSum]
  | cons i tail ih =>
    rw [powSum, List.length_cons]
    have h := ordinary_add_pow (powSum tail) i
    omega

def HasTwo (n : Nat) : Prop := ∃ p : Nat, 2^n / 3^p % 3 = 2

theorem even_of_noTwo {n : Nat} (h : ¬ HasTwo n) : n % 2 = 0 := by
  by_cases hn : n % 2 = 0
  · exact hn
  exfalso
  apply h
  refine ⟨0, ?_⟩
  have he : n = 2 * (n/2) + 1 := by omega
  simp only [Nat.pow_zero, Nat.div_one]
  conv => lhs; arg 1; arg 2; rw [he]
  rw [Nat.pow_add, Nat.pow_mul, Nat.mul_mod, Nat.pow_mod 4]
  simp

/-- These are the two mathematical hypotheses that the separate searches
are intended to establish. No search result is assumed by the definitions. -/
def BudgetTest (f : Nat → Nat) (budget : Nat) : Prop :=
  ∀ n, 8 < n → n % 2 = 0 → f n ≤ budget → HasTwo n

theorem balanced_ge18 (test : BudgetTest balanced 16)
    {n : Nat} (hn : 8 < n) (h : ¬ HasTwo n) : 18 ≤ balanced n := by
  have he := even_of_noTwo h
  have hp := balanced_parity n
  have hg : ¬ balanced n ≤ 16 := fun hw => h (test n hn he hw)
  omega

theorem ordinary_ge20 (test : BudgetTest ordinary 18)
    {n : Nat} (hn : 8 < n) (h : ¬ HasTwo n) : 20 ≤ ordinary n := by
  have he := even_of_noTwo h
  have hp := ordinary_parity n
  have hg : ¬ ordinary n ≤ 18 := fun hw => h (test n hn he hw)
  omega

theorem signed_ge18 (test : BudgetTest balanced 16)
    {n : Nat} (hn : 8 < n) (h : ¬ HasTwo n) (pos neg : List Nat)
    (he : n + powSum neg = powSum pos) : 18 ≤ pos.length + neg.length :=
  Nat.le_trans (balanced_ge18 test hn h) (balanced_le_signed_count n pos neg he)

theorem unsigned_ge20 (test : BudgetTest ordinary 18)
    (pos : List Nat) (hn : 8 < powSum pos) (h : ¬ HasTwo (powSum pos)) :
    20 ≤ pos.length :=
  Nat.le_trans (ordinary_ge20 test hn h) (ordinary_le_count pos)

theorem powSum_shift (l : List Nat) :
    powSum (l.map Nat.succ) = powSum l * 3 := by
  induction l with
  | nil => simp [powSum]
  | cons i tail ih =>
    rw [List.map_cons, powSum, ih, powSum, Nat.pow_succ, Nat.add_mul]

/-- The lower bound on signed representation length is attained. -/
theorem balanced_attained (n : Nat) :
    ∃ pos neg : List Nat, n + powSum neg = powSum pos ∧
      pos.length + neg.length = balanced n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n; exact ⟨[], [], by simp [powSum]⟩
    obtain ⟨pos, neg, h, len⟩ := ih ((n+1)/3) (by omega)
    rw [balanced_step n]
    have hr : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hr with hr|hr|hr
    · refine ⟨pos.map Nat.succ, neg.map Nat.succ, ?_, ?_⟩
      · rw [powSum_shift, powSum_shift]; omega
      · simp [hr, len]
    · refine ⟨0 :: pos.map Nat.succ, neg.map Nat.succ, ?_, ?_⟩
      · rw [powSum, powSum_shift, powSum_shift, Nat.pow_zero]; omega
      · simp [hr]; omega
    · refine ⟨pos.map Nat.succ, 0 :: neg.map Nat.succ, ?_, ?_⟩
      · rw [powSum, powSum_shift, powSum_shift, Nat.pow_zero]; omega
      · simp [hr]; omega

/-- The lower bound on unsigned representation length is attained. -/
theorem ordinary_attained (n : Nat) :
    ∃ pos : List Nat, powSum pos = n ∧ pos.length = ordinary n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n; exact ⟨[], by simp [powSum]⟩
    obtain ⟨pos, h, len⟩ := ih (n/3) (by omega)
    rw [ordinary_step n]
    have hr : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hr with hr|hr|hr
    · refine ⟨pos.map Nat.succ, ?_, ?_⟩
      · rw [powSum_shift]; omega
      · simp [hr, len]
    · refine ⟨0 :: pos.map Nat.succ, ?_, ?_⟩
      · rw [powSum, powSum_shift, Nat.pow_zero]; omega
      · simp [hr]; omega
    · refine ⟨0 :: 0 :: pos.map Nat.succ, ?_, ?_⟩
      · rw [powSum, powSum, powSum_shift, Nat.pow_zero]; omega
      · simp [hr]; omega

end Erdos406.Weights
end

-- Witness
section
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
end

-- Finite
section
namespace Erdos406

/-- Require a strictly earlier hit except at the sharpness witness. -/
def limit (i j l : Nat) : Nat :=
  if i = 20 ∧ j = 23 ∧ l = 29 then j+25 else j+24

theorem limit_le (i j l : Nat) : limit i j l ≤ j+25 := by
  unfold limit
  split <;> omega

/-- For small i at the upper endpoint j = 25, we also certify that the hit
    is in the moving part of the digit window. -/
def checkTriple (i j l : Nat) : Bool :=
  let n := triple i j l
  n == 2 || n == 8 ||
  (hasTwo n (limit i j l) && (!(i ≤ 2 && j == 25) || !hasTwo n j))

/-- l = j + e and j = i + d. There are 26 choices of e for each pair. -/
def row (i : Nat) : Bool :=
  (List.range (if i ≤ 2 then 26-i else 7)).all fun d =>
    (List.range 26).all fun e => checkTriple i (i+d) (i+d+e)

theorem useRow (i j l : Nat) (h : row i = true) (hij : i ≤ j) (hjl : j ≤ l)
    (he : l ≤ j+25) (hd : (i ≤ 2 ∧ j ≤ 25) ∨ (3 ≤ i ∧ j ≤ i+6))
    (h2 : triple i j l ≠ 2) (h8 : triple i j l ≠ 8) :
    ∃ p ≤ limit i j l, trit (triple i j l) p = 2 ∧ (i ≤ 2 → j = 25 → j < p) := by
  have h' := List.all_eq_true.mp h (j-i) (List.mem_range.mpr (by split <;> omega))
  have hc := List.all_eq_true.mp h' (l-j) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le hij, Nat.add_sub_of_le hjl] at hc
  simp only [checkTriple, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, h2, h8,
    false_or, hasTwo_iff] at hc
  obtain ⟨⟨p,hp,ht⟩,hx⟩ := hc
  refine ⟨p, hp, ht, ?_⟩
  intro hi hj
  simp [hi, hj] at hx
  apply Nat.lt_of_not_ge
  intro hn
  have heq := (hasTwo_iff (triple i j l) j).mpr ⟨p, hn, ht⟩
  rw [hj] at heq
  simp [heq] at hx
end Erdos406
end

-- Rows/Batch0
section
namespace Erdos406
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem row0 : row 0 = true := by decide +kernel
theorem row8 : row 8 = true := by decide +kernel
theorem row16 : row 16 = true := by decide +kernel
theorem row24 : row 24 = true := by decide +kernel

end Erdos406
end

-- Rows/Batch1
section
namespace Erdos406
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem row1 : row 1 = true := by decide +kernel
theorem row9 : row 9 = true := by decide +kernel
theorem row17 : row 17 = true := by decide +kernel
theorem row25 : row 25 = true := by decide +kernel

end Erdos406
end

-- Rows/Batch2
section
namespace Erdos406
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem row2 : row 2 = true := by decide +kernel
theorem row10 : row 10 = true := by decide +kernel
theorem row18 : row 18 = true := by decide +kernel
theorem row26 : row 26 = true := by decide +kernel

end Erdos406
end

-- Rows/Batch3
section
namespace Erdos406
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem row3 : row 3 = true := by decide +kernel
theorem row11 : row 11 = true := by decide +kernel
theorem row19 : row 19 = true := by decide +kernel
theorem row27 : row 27 = true := by decide +kernel

end Erdos406
end

-- Rows/Batch4
section
namespace Erdos406
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem row4 : row 4 = true := by decide +kernel
theorem row12 : row 12 = true := by decide +kernel
theorem row20 : row 20 = true := by decide +kernel
theorem row28 : row 28 = true := by decide +kernel

end Erdos406
end

-- Rows/Batch5
section
namespace Erdos406
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem row5 : row 5 = true := by decide +kernel
theorem row13 : row 13 = true := by decide +kernel
theorem row21 : row 21 = true := by decide +kernel
theorem row29 : row 29 = true := by decide +kernel

end Erdos406
end

-- Rows/Batch6
section
namespace Erdos406
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem row6 : row 6 = true := by decide +kernel
theorem row14 : row 14 = true := by decide +kernel
theorem row22 : row 22 = true := by decide +kernel
theorem row30 : row 30 = true := by decide +kernel

end Erdos406
end

-- Rows/Batch7
section
namespace Erdos406
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem row7 : row 7 = true := by decide +kernel
theorem row15 : row 15 = true := by decide +kernel
theorem row23 : row 23 = true := by decide +kernel
theorem row31 : row 31 = true := by decide +kernel

end Erdos406
end

-- Tables
section
namespace Erdos406

/-- Each row is computed by the kernel, including the two exceptional triples. -/
theorem rows : ∀ i : Nat, i ≤ 31 → row i = true
  | 0, _ => row0
  | 1, _ => row1
  | 2, _ => row2
  | 3, _ => row3
  | 4, _ => row4
  | 5, _ => row5
  | 6, _ => row6
  | 7, _ => row7
  | 8, _ => row8
  | 9, _ => row9
  | 10, _ => row10
  | 11, _ => row11
  | 12, _ => row12
  | 13, _ => row13
  | 14, _ => row14
  | 15, _ => row15
  | 16, _ => row16
  | 17, _ => row17
  | 18, _ => row18
  | 19, _ => row19
  | 20, _ => row20
  | 21, _ => row21
  | 22, _ => row22
  | 23, _ => row23
  | 24, _ => row24
  | 25, _ => row25
  | 26, _ => row26
  | 27, _ => row27
  | 28, _ => row28
  | 29, _ => row29
  | 30, _ => row30
  | 31, _ => row31
  | _+32, h => by omega

end Erdos406
end

-- Triple
section
/-!
# Arbitrary indices in the three-power family

The finite tables include only i ≤ 31 and the last gap ≤ 25.
The following lemmas transport the computed digit witnesses, without
any upper bound on the three original indices.
-/

namespace Erdos406

private theorem shiftOddHit (r t p k : Nat) (ht : t%2 = 1) (hp : p ≤ 2*r+1)
    (hh : trit (3^r*t-1) p = 2) :
    trit (3^(r+k)*t-1) (p+k) = 2 := by
  induction k with
  | zero => exact hh
  | succ k ih => rw [← Nat.add_assoc, ← Nat.add_assoc, odd_step _ _ _ ht (by omega), ih]

private theorem shiftEvenHit (a r t p k : Nat) (ht : t%2 = 0) (ha : 2^a < 3^(r+1))
    (hl : r+1 ≤ p) (hp : p ≤ 2*r+1) (hh : trit (a + 3^r*t) p = 2) :
    trit (a + 3^(r+k)*t) (p+k) = 2 := by
  induction k with
  | zero => exact hh
  | succ k ih =>
    have hb : 2^a < 3^(r+k+1) :=
      Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega))
    rw [← Nat.add_assoc r k 1, ← Nat.add_assoc p k 1,
        even_step a (r+k) t (p+k) ht hb (by omega) (by omega), ih]

theorem singleHit (i : Nat) (hi : 3 ≤ i) : ∃ p ≤ i+7, trit (3^i-1) p = 2 := by
  by_cases he : i = 3
  · subst i
    exact ⟨10, Nat.le_refl _, singleThree.1⟩
  exact ⟨i+5, by omega, (singleFirst i (by omega)).1⟩

private theorem bigTriple (i j l : Nat) (hj : 3 ≤ j) : 8 < triple i j l := by
  have : 3^3 ≤ 3^j := Nat.pow_le_pow_right (by decide) hj
  have hl : 3^j ≤ 3^i + 3^j + 3^l := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  unfold triple
  omega

private theorem leftForm (i j e : Nat) :
    triple i j (j+e) = (3^i - 1) + 3^j * (1 + 3^e) := by
  have : 0 < 3^i := Nat.pow_pos (by decide)
  rw [triple, Nat.pow_add, Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.sub_add_comm this]

private theorem rightForm (i d e : Nat) :
    triple i (i+d) (i+d+e) = 3^i * (1 + 3^d + 3^(d+e)) - 1 := by
  rw [triple, Nat.add_assoc i d e, Nat.pow_add 3 i d, Nat.pow_add 3 i (d+e),
      Nat.mul_add, Nat.mul_add, Nat.mul_one]

/-- Case 1 above the finite range. The low power is one of 1,4,256. -/
private theorem leftHit (i j l : Nat) (hi : i ≤ 2) (hj : 25 ≤ j)
    (hl : j ≤ l) (he : l ≤ j+25) :
    ∃ p ≤ j+24, trit (triple i j l) p = 2 := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hl
  have hbig := bigTriple i 25 (25+e) (by decide)
  obtain ⟨p,hp,hh,hlo⟩ := useRow i 25 (25+e) (rows i (by omega)) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hlp := hlo hi rfl
  have hp' : p ≤ 25+24 := by unfold limit at hp; split at hp <;> omega
  have hb : 2^(3^i-1) < 3^(25+1) :=
    Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right
      (Nat.pow_le_pow_right (by decide) hi) 1)) (by decide +kernel)
  have ht : (1+3^e)%2 = 0 := by have := odd3 e; omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [leftForm] at hh
  refine ⟨p+k, by omega, ?_⟩
  rw [leftForm]
  exact shiftEvenHit _ 25 _ p k ht hb hlp (by omega) hh

/-- Case 3 above the finite range. All three terms have a common large factor. -/
private theorem rightHit (i j l : Nat) (hi : 31 ≤ i) (hij : i ≤ j)
    (hj : j ≤ i+6) (hl : j ≤ l) (he : l ≤ j+25) :
    ∃ p ≤ j+24, trit (triple i j l) p = 2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hl
  have hbig := bigTriple 31 (31+d) (31+d+e) (by omega)
  obtain ⟨p,hp,hh,_⟩ := useRow 31 (31+d) (31+d+e) (rows 31 (by decide))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hp' : p ≤ 31+d+24 := by unfold limit at hp; split at hp <;> omega
  have ht : (1+3^d+3^(d+e))%2 = 1 := by
    have := odd3 d
    have := odd3 (d+e)
    omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [rightForm] at hh
  refine ⟨p+k, by omega, ?_⟩
  rw [rightForm]
  exact shiftOddHit 31 _ p k ht (by omega) hh

private theorem reduced (i j l : Nat) (hij : i ≤ j) (hjl : j ≤ l)
    (he : l ≤ j+25) (h2 : triple i j l ≠ 2) (h8 : triple i j l ≠ 8) :
    ∃ p ≤ limit i j l, trit (triple i j l) p = 2 := by
  have lb : j+24 ≤ limit i j l := by unfold limit; split <;> omega
  by_cases hleft : i ≤ 2 ∧ 25 ≤ j
  · obtain ⟨p,hp,hh⟩ := leftHit i j l hleft.1 hleft.2 hjl he
    exact ⟨p, by omega, hh⟩
  by_cases hgap : 3 ≤ i ∧ i+7 ≤ j
  · obtain ⟨p,hp,hh⟩ := singleHit i hgap.1
    exact ⟨p, by omega, (large_gap i j l p hgap.2 hjl hp).trans hh⟩
  by_cases hright : 31 ≤ i
  · obtain ⟨p,hp,hh⟩ := rightHit i j l hright hij (by omega) hjl he
    exact ⟨p, by omega, hh⟩
  obtain ⟨p,hp,hh,_⟩ := useRow i j l (rows i (by omega)) hij hjl he (by omega) h2 h8
  exact ⟨p,hp,hh⟩

/-- The stricter limit is j+24 at every triple except (20,23,29). -/
theorem sharpLimit (i j l : Nat) (hij : i ≤ j) (hjl : j ≤ l)
    (h2 : triple i j l ≠ 2) (h8 : triple i j l ≠ 8) :
    ∃ p ≤ limit i j l, trit (triple i j l) p = 2 := by
  by_cases he : l ≤ j+25
  · exact reduced i j l hij hjl he h2 h8
  have hbig : 8 < triple i j (j+25) := by
    have : 3^3 ≤ 3^(j+25) := Nat.pow_le_pow_right (by decide) (by omega)
    have hle : 3^(j+25) ≤ 3^i + 3^j + 3^(j+25) := Nat.le_add_left _ _
    unfold triple
    omega
  obtain ⟨p,hp,hh⟩ := reduced i j (j+25) hij (by omega) (by omega) (by omega) (by omega)
  have hb := limit_le i j (j+25)
  have hs := cap i j l p (by omega)
  rw [Nat.min_eq_right (by omega : j+25 ≤ l)] at hs
  refine ⟨p, ?_, hs.trans hh⟩
  unfold limit at hp ⊢
  split at hp <;> split <;> omega

/-- The main theorem, for all natural indices with no size restriction. -/
theorem threePowers (i j l : Nat) (hij : i ≤ j) (hjl : j ≤ l)
    (h2 : triple i j l ≠ 2) (h8 : triple i j l ≠ 8) :
    ∃ p ≤ j+25, trit (triple i j l) p = 2 := by
  obtain ⟨p,hp,hh⟩ := sharpLimit i j l hij hjl h2 h8
  exact ⟨p, Nat.le_trans hp (limit_le i j l), hh⟩

theorem threePowers_congruent (i j l n : Nat) (hij : i ≤ j) (hjl : j ≤ l)
    (h2 : triple i j l ≠ 2) (h8 : triple i j l ≠ 8)
    (hn : n % (2*3^(j+25)) = triple i j l % (2*3^(j+25))) :
    ∃ p ≤ j+25, trit n p = 2 := by
  obtain ⟨p,hp,hh⟩ := threePowers i j l hij hjl h2 h8
  exact ⟨p,hp,(trit_period _ _ _ p hn hp).trans hh⟩

theorem equality_iff (i j l : Nat) (hij : i ≤ j) (hjl : j ≤ l)
    (h2 : triple i j l ≠ 2) (h8 : triple i j l ≠ 8) :
    FirstAt (triple i j l) (j+25) ↔ i = 20 ∧ j = 23 ∧ l = 29 := by
  constructor
  · intro h
    obtain ⟨p,hp,hh⟩ := sharpLimit i j l hij hjl h2 h8
    unfold limit at hp
    split at hp
    · assumption
    · exact False.elim (h.2 p (by omega) hh)
  · rintro ⟨rfl,rfl,rfl⟩
    exact sharpWitness

end Erdos406
end

namespace Erdos406

/-- Plain mathematical statement, independent of names used by the checker. -/
theorem middleIndexBound (i j l : Nat) (hi : i ≤ j) (hj : j ≤ l)
    (h2 : 3^i + 3^j + 3^l - 1 ≠ 2)
    (h8 : 3^i + 3^j + 3^l - 1 ≠ 8) :
    ∃ p ≤ j+25, (2^(3^i + 3^j + 3^l - 1) / 3^p) % 3 = 2 :=
  threePowers i j l hi hj h2 h8

/-- For the family with n > 8, 25 is the smallest possible constant. -/
theorem optimalConstant (C : Nat) :
    (∀ i j l : Nat, i ≤ j → j ≤ l → 8 < 3^i + 3^j + 3^l - 1 →
      ∃ p ≤ j + C, (2^(3^i + 3^j + 3^l - 1) / 3^p) % 3 = 2) ↔ 25 ≤ C := by
  constructor
  · exact sharpLowerBound C
  · intro h i j l hij hjl hn
    obtain ⟨p,hp,hh⟩ := middleIndexBound i j l hij hjl (by omega) (by omega)
    exact ⟨p,by omega,hh⟩

end Erdos406

open Erdos406
#check middleIndexBound
#check optimalConstant
#check equality_iff
#print axioms middleIndexBound
#print axioms optimalConstant
#print axioms equality_iff
#print axioms threePowers_congruent
#print axioms sharpWitness
#print axioms singleFirst
