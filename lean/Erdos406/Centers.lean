import Erdos406.Weights
import Erdos406.Period

/-!
# Reduction to the five exponent centers

The only finite calculation in the proof of the residue classification below
is the table of the 54 possible exponents modulo 54. It is kernel-reduced.
-/

namespace Erdos406.Weights

def PositiveCenter (n r t a : Nat) : Prop :=
  ((a = 0 ∨ a = 2) ∧ 2 ≤ r ∨ a = 8 ∧ 3 ≤ r) ∧
  n = a + 3^r*t ∧ balanced n = balanced a + balanced t ∧
  ordinary n = ordinary a + ordinary t

def NegativeCenter (n r t b : Nat) : Prop :=
  (b = 1 ∧ 3 ≤ r ∨ b = 3 ∧ 2 ≤ r) ∧
  n + b = 3^r*t ∧ balanced n = 1 + balanced t ∧
  ordinary n = 2*r - ordinary (b-1) + ordinary (t-1)

private theorem balanced_triple (v : Nat) : balanced (3*v) = balanced v := by
  rw [balanced_step (3*v), show 3*v % 3 = 0 by omega,
      show (3*v+1)/3 = v by omega]
  simp

private theorem ordinary_triple (v : Nat) : ordinary (3*v) = ordinary v := by
  rw [ordinary_step (3*v), show 3*v % 3 = 0 by omega,
      show 3*v/3 = v by omega]
  simp

theorem balanced_pow_mul (r t : Nat) : balanced (3^r*t) = balanced t := by
  induction r with
  | zero => simp
  | succ r ih => rw [Nat.pow_succ', Nat.mul_assoc, balanced_triple, ih]

theorem ordinary_pow_mul (r t : Nat) : ordinary (3^r*t) = ordinary t := by
  induction r with
  | zero => simp
  | succ r ih => rw [Nat.pow_succ', Nat.mul_assoc, ordinary_triple, ih]

theorem balanced_split (a r t : Nat) (ha : 2*a < 3^r) :
    balanced (a + 3^r*t) = balanced a + balanced t := by
  induction r generalizing a with
  | zero =>
    have : a = 0 := by omega
    simp [this]
  | succ r ih =>
    have hodd := Erdos406.odd3 r
    rw [Nat.pow_succ'] at ha ⊢
    rw [Nat.mul_assoc, balanced_step (a+3*(3^r*t)), balanced_step a,
        show (a+3*(3^r*t))%3 = a%3 by omega,
        show (a+3*(3^r*t)+1)/3 = (a+1)/3 + 3^r*t by omega,
        ih ((a+1)/3) (by omega), Nat.add_assoc]

theorem ordinary_split (a r t : Nat) (ha : a < 3^r) :
    ordinary (a + 3^r*t) = ordinary a + ordinary t := by
  induction r generalizing a with
  | zero =>
    have : a = 0 := by omega
    simp [this]
  | succ r ih =>
    rw [Nat.pow_succ'] at ha ⊢
    rw [Nat.mul_assoc, ordinary_step (a+3*(3^r*t)), ordinary_step a,
        show (a+3*(3^r*t))%3 = a%3 by omega,
        show (a+3*(3^r*t))/3 = a/3 + 3^r*t by omega,
        ih (a/3) (by omega), Nat.add_assoc]

theorem positive_center {n r t a : Nat}
    (ha : ((a = 0 ∨ a = 2) ∧ 2 ≤ r ∨ a = 8 ∧ 3 ≤ r))
    (h : n = a + 3^r*t) : PositiveCenter n r t a := by
  have h2 : 2*a < 3^r := by
    rcases ha with ⟨_, hr⟩|⟨_, hr⟩
    · have hh := Nat.pow_le_pow_right (show 0 < 3 by decide) hr
      omega
    · have hh := Nat.pow_le_pow_right (show 0 < 3 by decide) hr
      omega
  exact ⟨ha, h, h.symm ▸ balanced_split a r t h2, h.symm ▸ ordinary_split a r t (by omega)⟩

private theorem sub_one (r t : Nat) (ht : 0 < t) :
    ordinary (3^r*t - 1) = 2*r + ordinary (t-1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hp := Nat.mul_pos (Nat.pow_pos (show 0 < 3 by decide) (n := r)) ht
    rw [Nat.pow_succ', Nat.mul_assoc, ordinary_step (3*(3^r*t)-1),
        show (3*(3^r*t)-1)%3 = 2 by omega,
        show (3*(3^r*t)-1)/3 = (3^r*t)-1 by omega, ih]
    omega

private theorem sub_one_bal (r t : Nat) (ht : 0 < t) :
    balanced (3^(r+1)*t - 1) = 1 + balanced t := by
  have hp := Nat.mul_pos (Nat.pow_pos (show 0 < 3 by decide) (n := r)) ht
  rw [Nat.pow_succ', Nat.mul_assoc, balanced_step (3*(3^r*t)-1),
      show (3*(3^r*t)-1)%3 = 2 by omega,
      show (3*(3^r*t)-1+1)/3 = 3^r*t by omega, balanced_pow_mul]
  rfl

theorem negative_center {n r t b : Nat}
    (hb : (b = 1 ∧ 3 ≤ r ∨ b = 3 ∧ 2 ≤ r))
    (h : n + b = 3^r*t) : NegativeCenter n r t b := by
  have ht : 0 < t := by
    by_cases hz : t = 0
    · rw [hz, Nat.mul_zero] at h
      omega
    · omega
  refine ⟨hb, h, ?_⟩
  rcases hb with ⟨rfl,hr⟩|⟨rfl,hr⟩
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ r by omega)
    rw [Nat.add_comm 1 k] at h ⊢
    rw [show n = 3^(k+1)*t - 1 by omega, sub_one_bal k t ht, sub_one (k+1) t ht]
    simp
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [Nat.add_comm 2 k] at h ⊢
    rw [Nat.pow_succ', Nat.mul_assoc] at h
    rw [show n = 3 * (3^(k+1)*t - 1) by omega,
        balanced_triple, ordinary_triple, sub_one_bal k t ht, sub_one (k+1) t ht]
    have ho : ordinary (3-1) = 2 := by rw [ordinary_step]; simp
    omega


/-- Extract all factors of 3, preserving the lower bound on the valuation. -/
theorem peel (m k : Nat) (hm : 0 < m) (hk : m % 3^k = 0) :
    ∃ r t : Nat, k ≤ r ∧ t % 3 ≠ 0 ∧ m = 3^r*t := by
  have aux (x : Nat) (hx : 0 < x) :
      ∃ s u : Nat, u % 3 ≠ 0 ∧ x = 3^s*u := by
    induction x using Nat.strongRecOn with
    | ind x ih =>
      by_cases h : x % 3 = 0
      · obtain ⟨s,u,hu,he⟩ := ih (x/3) (by omega) (by omega)
        refine ⟨s+1,u,hu,?_⟩
        rw [Nat.pow_succ', Nat.mul_assoc, ← he]
        omega
      · exact ⟨0,x,h,by simp⟩
  obtain ⟨x,hx⟩ := Nat.dvd_of_mod_eq_zero hk
  have hxpos : 0 < x := by
    by_cases h : x = 0
    · rw [h, Nat.mul_zero] at hx
      omega
    · omega
  obtain ⟨s,u,hu,he⟩ := aux x hxpos
  refine ⟨k+s,u,by omega,hu,?_⟩
  rw [Nat.pow_add, Nat.mul_assoc, ← he, ← hx]

set_option maxHeartbeats 1000000 in
private theorem low_table :
    ∀ z : Fin 54, z.val % 2 = 0 →
      (2^z.val % 81) % 3 ≠ 2 →
      (2^z.val % 81) / 3 % 3 ≠ 2 →
      (2^z.val % 81) / 9 % 3 ≠ 2 →
      (2^z.val % 81) / 27 % 3 ≠ 2 →
      z.val % 9 = 0 ∨ z.val % 9 = 2 ∨ z.val % 27 = 8 ∨
        z.val % 27 = 26 ∨ z.val % 9 = 6 := by
  decide +kernel

theorem low_residues {n : Nat} (h : ¬ HasTwo n) :
    n % 9 = 0 ∨ n % 9 = 2 ∨ n % 27 = 8 ∨ n % 27 = 26 ∨ n % 9 = 6 := by
  have hn := even_of_noTwo h
  have hpow : 2^(n%54) % 81 = 2^n % 81 :=
    Erdos406.period (n%54) n 3 (Nat.mod_mod n 54)
  have nd (p : Nat) : (2^n / 3^p) % 3 ≠ 2 := fun eq => h ⟨p,eq⟩
  have d0 := nd 0
  have d1 := nd 1
  have d2 := nd 2
  have d3 := nd 3
  simp only [Nat.pow_zero, Nat.div_one, Nat.pow_one, show 3^2 = 9 by decide,
             show 3^3 = 27 by decide] at d0 d1 d2 d3
  have ht := low_table ⟨n%54,by omega⟩
  simp only [hpow] at ht
  have hh := ht (by omega) (by omega) (by omega) (by omega) (by omega)
  omega


/-- An exceptional exponent must have a five-center decomposition. Both
cost identities are part of each center predicate, including for the
two negative centers where ordinary digits require a borrow. -/
theorem centers {n : Nat} (hn : 8 < n) (h : ¬ HasTwo n) :
    ∃ r t : Nat, t % 3 ≠ 0 ∧
      ((∃ a : Nat, PositiveCenter n r t a) ∨ (∃ b : Nat, NegativeCenter n r t b)) := by
  rcases low_residues h with hr|hr|hr|hr|hr
  · obtain ⟨r,t,hk,ht,he⟩ := peel n 2 (by omega) hr
    exact ⟨r,t,ht,Or.inl ⟨0,positive_center (by omega) (by omega)⟩⟩
  · obtain ⟨r,t,hk,ht,he⟩ := peel (n-2) 2 (by omega) (by omega)
    exact ⟨r,t,ht,Or.inl ⟨2,positive_center (by omega) (by omega)⟩⟩
  · obtain ⟨r,t,hk,ht,he⟩ := peel (n-8) 3 (by omega) (by omega)
    exact ⟨r,t,ht,Or.inl ⟨8,positive_center (by omega) (by omega)⟩⟩
  · obtain ⟨r,t,hk,ht,he⟩ := peel (n+1) 3 (by omega) (by omega)
    exact ⟨r,t,ht,Or.inr ⟨1,negative_center (by omega) he⟩⟩
  · obtain ⟨r,t,hk,ht,he⟩ := peel (n+3) 2 (by omega) (by omega)
    exact ⟨r,t,ht,Or.inr ⟨3,negative_center (by omega) he⟩⟩

/-- Consequence of the borrow formula for ordinary digit sum at most 18. -/
theorem negative_bound {n r t b : Nat} (hc : NegativeCenter n r t b)
    (hs : ordinary n ≤ 18) :
    (b = 1 ∧ r ≤ 9) ∨ (b = 3 ∧ r ≤ 10) := by
  obtain ⟨hb, _, _, ho⟩ := hc
  rcases hb with ⟨rfl,_⟩|⟨rfl,_⟩
  · rw [show 1-1 = 0 by decide, ordinary_zero] at ho
    omega
  · have hv : ordinary (3-1) = 2 := by rw [ordinary_step]; simp
    omega

end Erdos406.Weights
