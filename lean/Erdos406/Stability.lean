import Erdos406.ScaleOdd
import Erdos406.ScaleEven

/-!
# Bounding the position parameter for the sparse-exponent searches

For any of the five centers, `window` identifies the 160 output trits at
positions r+1 through r+160 with the corresponding trits for a representative
at most 161.  This applies even when t has arbitrarily large support.

To transfer a lower-place 2 from a representative to the original exponent,
apply `transfer` with the same t and center.  This lemma does not itself
calculate the trits or prove the search exhausts all admissible t.
-/

namespace Erdos406.Stability

private theorem shrinkMod {x y m n : Nat} (h : x%m = y%m) (hd : n ∣ m) :
    x%n = y%n := by
  rw [← Nat.mod_mod_of_dvd x hd, ← Nat.mod_mod_of_dvd y hd, h]

private theorem timesThree {x y m : Nat} (h : x%m = y%m) :
    (3*x)%(3*m) = (3*y)%(3*m) := by
  rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, h]

private theorem scaleTwice (r t p : Nat) (ht : t % 2 = 1) (hp : p ≤ 2*r+1) :
    (2^(3^(r+2)*t)+1) % 3^(p+3) = (9*(2^(3^r*t)+1)) % 3^(p+3) := by
  have e₁ := shrinkMod (scale r t ht) (Nat.pow_dvd_pow 3 (show p+2 ≤ 2*r+3 by omega))
  have e₂ := shrinkMod (scale (r+1) t ht)
    (Nat.pow_dvd_pow 3 (show p+3 ≤ 2*(r+1)+3 by omega))
  rw [e₂, Nat.pow_succ 3 (p+2), Nat.mul_comm _ 3,
      show 9*(2^(3^r*t)+1) = 3*(3*(2^(3^r*t)+1)) by omega]
  exact timesThree e₁

private theorem cancelEight (x y m : Nat) (hm : m % 2 = 1)
    (h : (8*x+1)%m = (8*y+1)%m) : x%m = y%m := by
  have e : (8*x)%m = (8*y)%m := by
    have ha := congrArg (fun z => (z + (m-1)) % m) h
    dsimp only at ha
    rw [Nat.mod_add_mod, Nat.mod_add_mod, Nat.add_assoc, Nat.add_assoc (8*y),
        show 1+(m-1)=m by omega, Nat.add_mod_right, Nat.add_mod_right] at ha
    exact ha
  let inv := m/2 + 1
  have hi : inv * 2 = m + 1 := by unfold inv; omega
  have cancel (a b : Nat) (hab : (2*a)%m = (2*b)%m) : a%m=b%m := by
    have undo (z : Nat) : inv * (2*z % m) % m = z % m := by
      rw [Nat.mul_mod_mod, ← Nat.mul_assoc, hi, Nat.add_mul, Nat.one_mul, Nat.mul_add_mod]
    rw [← undo a, ← undo b, hab]
  apply cancel
  apply cancel
  apply cancel
  rw [show 2*(2*(2*x)) = 8*x by omega, show 2*(2*(2*y)) = 8*y by omega]
  exact e

private theorem predThree (r t : Nat) (hr : 1 ≤ r) (ht : 0 < t) :
    2 ^ (3 ^ r * t) = 8 * 2 ^ (3 ^ r * t - 3) := by
  have h : 3 ≤ 3^r*t :=
    Nat.le_trans (Nat.le_self_pow (show r ≠ 0 by omega) 3)
      (Nat.le_mul_of_pos_right _ ht)
  rw [show 8=2^3 by decide, Nat.mul_comm (2^3), ← Nat.pow_add, Nat.sub_add_cancel h]

/-- The center −3 has a period of two in the valuation. -/
theorem negThree_step (r t p : Nat) (hr : 1 ≤ r) (ht : t % 2 = 1) (hp : p ≤ 2*r+1) :
    trit (3^(r+2)*t - 3) (p+2) = trit (3^r*t - 3) p := by
  have h := scaleTwice r t p ht hp
  rw [predThree (r+2) t (by omega) (by omega), predThree r t hr (by omega)] at h
  have hm : 3^(p+3) % 2 = 1 := by
    rw [Nat.pow_mod]
    change 1^(p+3) % 2 = 1
    rw [Nat.one_pow]
  let x := 2 ^ (3^(r+2)*t - 3)
  let y := 2 ^ (3^r*t - 3)
  have shift : x % 3^(p+3) = (9*y+1) % 3^(p+3) := by
    apply cancelEight x (9*y+1) _ hm
    rw [show 8*(9*y+1)+1 = 9*(8*y+1) by omega]
    exact h
  change x / 3^(p+2) % 3 = y / 3^p % 3
  rw [← trit_mod_window x (p+2) (p+2) (Nat.le_refl _), shift,
      trit_mod_window _ (p+2) (p+2) (Nat.le_refl _), Nat.pow_add 3 p 2,
      Nat.mul_comm (3^p) (3^2), ← Nat.div_div_eq_div_mul,
      Nat.mul_add_div (by decide : 9 > 0)]
  rfl

inductive Center where
  | zero | two | eight | negOne | negThree
  deriving DecidableEq, Repr

def Center.parity : Center → Nat
  | .negOne | .negThree => 1
  | _ => 0

def Center.exponent (c : Center) (r t : Nat) : Nat :=
  match c with
  | .zero => 3^r*t
  | .two => 2 + 3^r*t
  | .eight => 8 + 3^r*t
  | .negOne => 3^r*t - 1
  | .negThree => 3^r*t - 3

def representative (r : Nat) : Nat := min r (160 + r%2)

theorem representative_le (r : Nat) : representative r ≤ 161 := by
  unfold representative
  omega

private theorem evenPair (a r t p : Nat) (hr : 160 ≤ r)
    (ha : a ≤ 8) (ht : t % 2 = 0) (hl : r+1 ≤ p) (hp : p ≤ 2*r+1) :
    trit (a + 3^(r+2)*t) (p+2) = trit (a + 3^r*t) p := by
  have bound (s : Nat) (hs : 160 ≤ s) : 2^a < 3^(s+1) := by
    exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) ha)
      (Nat.lt_of_lt_of_le (by decide : 2^8 < 3^6)
        (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [even_step a (r+1) t (p+1) ht (bound (r+1) (by omega)) (by omega) (by omega),
      even_step a r t p ht (bound r hr) hl hp]

private theorem pair (c : Center) (r t p : Nat) (hr : 160 ≤ r)
    (ht : t % 2 = c.parity) (hl : r+1 ≤ p) (hp : p ≤ 2*r+1) :
    trit (c.exponent (r+2) t) (p+2) = trit (c.exponent r t) p := by
  cases c with
  | zero => simpa only [Center.exponent, Nat.zero_add] using
      evenPair 0 r t p hr (by decide) ht hl hp
  | two => exact evenPair 2 r t p hr (by decide) ht hl hp
  | eight => exact evenPair 8 r t p hr (by decide) ht hl hp
  | negOne =>
    have h : t%2=1 := ht
    simp only [Center.exponent]
    rw [odd_step (r+1) t (p+1) h (by omega), odd_step r t p h hp]
  | negThree => exact negThree_step r t p (by omega) ht hp

/-- Above 159, reduce r to 160 or 161 of the same parity. All earlier
positions are unchanged as representatives. -/
theorem window (c : Center) (r t d : Nat) (ht : t % 2 = c.parity) (hd : d < 160) :
    trit (c.exponent r t) (r+1+d) =
    trit (c.exponent (representative r) t) (representative r+1+d) := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases hr : r ≤ 161
    · rw [show representative r = r by unfold representative; omega]
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ r by omega)
    rw [Nat.add_comm 2 s]
    have he : representative (s+2) = representative s := by
      unfold representative
      omega
    rw [show s+2+1+d = (s+1+d)+2 by omega, pair c s t (s+1+d)
          (by omega) ht (by omega) (by omega), he]
    exact ih s (by omega)

/-- A 2 in the relative window of the representative proves one in the
relative window of the original exponent. -/
theorem transfer (c : Center) (r t : Nat) (ht : t % 2 = c.parity)
    (h : ∃ d < 160, trit (c.exponent (representative r) t) (representative r+1+d) = 2) :
    ∃ d < 160, trit (c.exponent r t) (r+1+d) = 2 := by
  obtain ⟨d, hd, he⟩ := h
  exact ⟨d, hd, (window c r t d ht hd).trans he⟩

end Erdos406.Stability
namespace Erdos406.Stability

/-- All nonnegative centers work with a single representative above 158. -/
theorem windowPos (a r t d : Nat) (ha : a ≤ 8) (ht : t % 2 = 0) (hd : d < 160) :
    trit (a + 3^r*t) (r+1+d) =
    trit (a + 3^(min r 159)*t) (min r 159+1+d) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    by_cases hr : r < 159
    · rw [Nat.min_eq_left (show r+1 ≤ 159 by omega)]
    have hc : 2^a < 3^(r+1) :=
      Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) ha)
        (Nat.lt_of_lt_of_le (by decide : 2^8 < 3^6)
          (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [show r+1+1+d = r+1+d+1 by omega,
        even_step a r t (r+1+d) ht hc (by omega) (by omega),
        show min (r+1) 159 = min r 159 by omega]
    exact ih

/-- The negative centers use alternating representatives. -/
theorem windowNeg (b r t d : Nat) (hb : b = 1 ∨ b = 3) (ht : t % 2 = 1) (hd : d < 160) :
    trit (3^r*t - b) (r+1+d) =
    trit (3^(representative r)*t - b) (representative r+1+d) := by
  rcases hb with rfl|rfl
  · exact window .negOne r t d ht hd
  · exact window .negThree r t d ht hd

end Erdos406.Stability
