import Erdos406.Reach
import Erdos406.ReachOrd
import Erdos406.ModBase
namespace Erdos406.Sparse

theorem positive_power (r p a t n : Nat)
    (he : n % 2 = 0) (hn : n = a + 3^r*t) :
    let m := 3^(r+1+p)
    ((m-2)^a % m) * (liftBy m r (m-2))^t % m = 2^n % m := by
  dsimp only
  rw [← Nat.mul_mod_mod _ ((liftBy _ _ _) ^ t), lifted_pow, Nat.mul_mod_mod, Nat.mod_mul_mod,
    ← Nat.pow_add, ← hn, g_even _ n (by omega) he]

theorem negative_power (r p b t n : Nat)
    (he : n % 2 = 0) (hn : n + b = 3^r*t) :
    let m := 3^(r+1+p)
    (((m-1)/2)^b % m) * (liftBy m r (m-2))^t % m = 2^n % m := by
  let m := 3^(r+1+p)
  have h : ((m-1)/2)^b * (m-2)^b % m = 1 % m := by
    rw [Nat.mul_comm, ← Nat.mul_pow, Nat.pow_mod, init_inv (r+1+p) (by omega),
        ← Nat.pow_mod, Nat.one_pow]
  dsimp only
  rw [← Nat.mul_mod_mod _ ((liftBy _ _ _) ^ t), lifted_pow, Nat.mul_mod_mod, Nat.mod_mul_mod,
      ← hn, Nat.add_comm n, Nat.pow_add (m-2) b n, ← Nat.mul_assoc,
      ← Nat.mod_mul_mod _ ((3^(r+1+p)-2)^n), h,
      Nat.mod_mul_mod, Nat.one_mul, g_even _ n (by omega) he]

private theorem reach_raw (kind : Mode) (a : Int) (n r t p w : Nat)
    (hn : if a < 0 then n + a.natAbs = 3^r*t else n = a.natAbs + 3^r*t)
    (he : n%2 = 0) (ht : t%3 ≠ 0)
    (hc : (if kind == .balanced then Weights.balanced t
           else Weights.ordinary (if a < 0 then t-1 else t)) ≤ w) :
    let I := build kind a r p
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
  change Reaches m (build kind a r p).frames w y (2^n%m)
  rw [← hp]
  cases kind with
  | balanced =>
    exact balanced_reaches m p _ _ _ t _ y false (.inr ht) hc
      (lifted_inv (r+1+p) r (by omega)) (order_g r p) hy
  | ordinary =>
    apply ordinary_reaches _ _ _ _ _ _ _ false (decide (a<0)) (.inr ht) (fun _ => ht) _ (order_g r p) hy
    simpa using hc

/-- The search with a nonnegative center covers this even exponent. -/
theorem reach_pos (kind : Mode) (a r t n w p : Nat) (he : n % 2 = 0)
    (hn : n = a + 3^r*t) (ht : t % 3 ≠ 0)
    (hc : (if kind == .balanced then Weights.balanced t else Weights.ordinary t) ≤ w) :
    let I := build kind (a : Int) r p
    Reaches I.modulus I.frames w I.initial (2^n % I.modulus) := by
  apply reach_raw kind (a : Int) n r t p w _ he ht
  · simpa using hc
  · simpa using hn

/-- For a negative center, ordinary digits borrow one unit from t. -/
theorem reach_neg (kind : Mode) (b r t n w p : Nat) (hb : 0 < b)
    (he : n % 2 = 0) (hn : n + b = 3^r*t) (ht : t % 3 ≠ 0)
    (hc : (if kind == .balanced then Weights.balanced t else Weights.ordinary (t-1)) ≤ w) :
    let I := build kind (-(b : Int)) r p
    Reaches I.modulus I.frames w I.initial (2^n % I.modulus) := by
  apply reach_raw kind (-(b : Int)) n r t p w _ he ht
  · simpa [hb] using hc
  · simpa [hb] using hn

end Erdos406.Sparse
