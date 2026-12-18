import Erdos406.Scale
import Erdos406.Power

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
