import Erdos406.Chunks
import Erdos406.Fees
import Erdos406.Jobs
import Erdos406.Paths

/-!
# A local balanced-weight test

Only the balanced digits in positions 0 through r+159 need to satisfy the
weight budget. There is no condition on any higher digit of the exponent.
The finite hypothesis is the same signed sweep used for the global result.
-/

namespace Erdos406.Sparse

/-- The number of nonzero balanced digits in positions 0 through k−1. -/
def balancedPrefix (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => (if n % 3 = 0 then 0 else 1) + balancedPrefix ((n+1)/3) k

namespace PrefixProof

private def dropLow (n : Nat) : Nat → Nat
  | 0 => n
  | k+1 => dropLow ((n+1)/3) k

private theorem splitWeight (n r : Nat) :
    balancedPrefix n r + Weights.balanced (dropLow n r) = Weights.balanced n := by
  induction r generalizing n with
  | zero => simp [dropLow, balancedPrefix]
  | succ r ih =>
    rw [balancedPrefix, dropLow, Nat.add_assoc, ih, Weights.balanced_step n]

private theorem splitPrefix (n r k : Nat) :
    balancedPrefix n (r+k) = balancedPrefix n r + balancedPrefix (dropLow n r) k := by
  induction r generalizing n with
  | zero => simp [dropLow, balancedPrefix]
  | succ r ih =>
    rw [Nat.succ_add, balancedPrefix, balancedPrefix, dropLow,
        ih, Nat.add_assoc]

/-- Rounding at a half-power threshold recovers the exact tail t. -/
private theorem rounded (r t n : Nat)
    (h₁ : 2*n < 2*(3^r*t) + 3^r) (h₂ : 2*(3^r*t) < 2*n + 3^r) :
    dropLow n r = t := by
  induction r generalizing n with
  | zero =>
    simp only [Nat.pow_zero, Nat.one_mul] at h₁ h₂
    rw [dropLow]; omega
  | succ r ih =>
    rw [Nat.pow_succ', Nat.mul_assoc] at h₁ h₂
    rw [dropLow]
    have := odd3 r
    apply ih <;> omega

theorem cost (r t n : Nat)
    (h : (∃ a, Weights.PositiveCenter n r t a) ∨ (∃ b, Weights.NegativeCenter n r t b)) :
    balancedPrefix n (r+160) + Weights.balanced t =
    Weights.balanced n + balancedPrefix t 160 := by
  have e : dropLow n r = t := by
    have h₉ (hr : 2 ≤ r) : 9 ≤ 3^r := Nat.pow_le_pow_right (n := 3) (by decide) hr
    have h₂₇ (hr : 3 ≤ r) : 27 ≤ 3^r := Nat.pow_le_pow_right (n := 3) (by decide) hr
    rcases h with ⟨a, ⟨ha, hn, _⟩⟩ | ⟨b, ⟨hb, hn, _⟩⟩
    · rcases ha with ⟨hl,hr⟩|⟨hl,hr⟩
      · have := h₉ hr
        apply rounded <;> omega
      · have := h₂₇ hr
        apply rounded <;> omega
    · have := h₉ (by omega)
      apply rounded <;> omega
  rw [splitPrefix, ← splitWeight n r, e]
  omega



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

/-- Prefix version of balanced_reaches. After the last step, the remaining tail need not be zero.
The order hypothesis makes all digits beyond the window irrelevant. -/
private theorem prefix_reaches (m p d u v t w y : Nat) (z : Bool)
    (hz : z = true ∨ t % 3 ≠ 0) (hcost : balancedPrefix t p ≤ w)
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
    have hq : balancedPrefix q p ≤ w := by
      rw [balancedPrefix] at hcost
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
    · have hw : 1 + balancedPrefix q p ≤ w := by
        rw [balancedPrefix, if_neg h0] at hcost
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

theorem path (a : Int) (n r t w p : Nat)
    (hn : if a < 0 then n + a.natAbs = 3^r*t else n = a.natAbs + 3^r*t)
    (he : n%2 = 0) (ht : t%3 ≠ 0) (hc : balancedPrefix t p ≤ w) :
    let I := build .balanced a r p
    Reaches I.modulus I.frames w I.initial (2^n % I.modulus) := by
  let m := 3^(r+1+p)
  let y := (if a < 0 then (m-1)/2 else m-2) ^ a.natAbs % m
  have hy : y < m := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hp : y * (liftBy m r (m-2))^t % m = 2^n % m := by
    unfold y
    split <;> rename_i hs
    · rw [if_pos hs] at hn
      exact negative_power _ _ _ _ _ he hn
    · rw [if_neg hs] at hn
      exact positive_power _ _ _ _ _ he hn
  change Reaches m (build .balanced a r p).frames w y (2^n%m)
  rw [← hp]
  exact prefix_reaches m p _ _ _ t _ y false (.inr ht) hc
    (lifted_inv (r+1+p) r (by omega)) (order_g r p) hy

theorem negJob (n r t b : Nat) (h : Weights.NegativeCenter n r t b) :
    (-(b : Int), representativeFor .balanced (-(b : Int)) r) ∈ jobs .balanced 16 160 := by
  have hn : 0 < 3^r - b := by
    have hr := h.1
    have h₉ : 9 ≤ 3^r := Nat.pow_le_pow_right (n:=3) (by decide)
      (show 2 ≤ r by omega)
    omega
  have h' : Weights.NegativeCenter (3^r-b) r 1 b :=
    Weights.negative_center h.1 (by rw [Nat.mul_one]; omega)
  apply neg_job .balanced (3^r-b) r 1 b h'
  change Weights.balanced (3^r-b) ≤ 16
  rw [h'.2.2.1, Weights.balanced_step 1]
  simp

end PrefixProof

/-- Local strengthening of the signed sweep. The budget only covers the
lowest r+160 balanced digits of n. Any higher digits are unrestricted. -/
theorem balanced160_bound (runOK : sweep .balanced 160 = true)
    (n r t : Nat) (he : n%2=0) (ht : t%3 ≠ 0) (hw : balancedPrefix n (r+160) ≤ 16)
    (hc : (∃ a : Nat, Weights.PositiveCenter n r t a) ∨
          (∃ b : Nat, Weights.NegativeCenter n r t b)) :
    ∃ p : Nat, r < p ∧ p ≤ r+160 ∧ trit n p = 2 := by
  apply Classical.byContradiction
  intro h
  have win : Window n r 160 := by
    intro i hi hit
    exact h ⟨r+1+i, by omega, by omega, hit⟩
  have checks := excluded .balanced 160 runOK
  have eq := PrefixProof.cost r t n hc
  rcases hc with ⟨a,ha⟩ | ⟨b,hb⟩
  · have hd := ha.1
    have hh := capPositive .balanced r t a n (by omega) ha.2.1 he win
    let s := representativeFor .balanced (a : Int) r
    let c := centerFee .balanced (a : Int) s
    have fee : c + Weights.balanced t = Weights.balanced n :=
      pos_fee .balanced n r t a ha
    have hpath := PrefixProof.path (a : Int) (a+3^s*t) s t (16-c) 160
      (by simp [show ¬ (a:Int) < 0 by omega]) hh.1 ht (by omega)
    have hcheck := checks _ (pos_job .balanced n r t a ha)
    have hcost : c ≤ 16 := by omega
    exact hcheck hcost _ hpath (clean_of_window .balanced _ _ _ _ hh.2)
  · have hd := hb.1
    obtain ⟨n', hform, he', hw'⟩ :=
      capNegative .balanced r t b n (by omega) (by omega) hb.2.1 he win
    let s := representativeFor .balanced (-(b : Int)) r
    let c := centerFee .balanced (-(b : Int)) s
    have fee : c + Weights.balanced t = Weights.balanced n :=
      neg_fee .balanced n r t b hb
    have hpath := PrefixProof.path (-(b : Int)) n' s t (16-c) 160
      (by simpa [show 0 < b by omega] using hform) he' ht (by omega)
    have hcheck := checks _ (PrefixProof.negJob n r t b hb)
    have hcost : c ≤ 16 := by omega
    exact hcheck hcost _ hpath (clean_of_window .balanced _ _ _ _ hw')

end Erdos406.Sparse
