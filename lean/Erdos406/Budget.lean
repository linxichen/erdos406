import Erdos406.Chunks
import Erdos406.ChunksAt
import Erdos406.Fees
import Erdos406.Paths

/-!
# The ordinary digit-sum test at an arbitrary budget and precision

`Local122.lean` fixes the budget 18 and the precision 122. Nothing in that
argument depends on the two numbers, so this file repeats it with a budget
`w` and a precision `P ≥ 6` as parameters. One Boolean sweep then gives

  if `n > 8` and `2^n` has no ternary digit 2, the digit sum of `n` exceeds `w`.

For even `w` parity improves this to `w + 2`. The sweep itself is a separate
finite computation, exactly as for the budget 18.
-/

namespace Erdos406.Sparse

/-- The fixed-budget sweeps of `Chunks.lean` are instances of the general one. -/
theorem sweepAt_budget (kind : Mode) (p : Nat) :
    sweepAt kind kind.budget p = sweep kind p := rfl

namespace AnyBudget

private theorem memOrd (w P : Nat) (a : Int) (r : Nat)
    (ha : a ∈ centers) (hlo : minR a ≤ r)
    (hhi : r ≤ if a < 0 then (w + (if a == -3 then 2 else 0)) / 2 else P - 1) :
    (a,r) ∈ jobs .ordinary w P := by
  unfold jobs
  refine List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨r, ?_, rfl⟩⟩
  rw [List.mem_range'_1]
  refine ⟨hlo, ?_⟩
  dsimp only
  omega

private theorem posOrd (w P a r : Nat) (hP : 4 ≤ P)
    (ha : (a = 0 ∨ a = 2) ∧ 2 ≤ r ∨ a = 8 ∧ 3 ≤ r) :
    ((a : Int), min r (P-1)) ∈ jobs .ordinary w P := by
  rcases ha with ⟨rfl|rfl, hr⟩ | ⟨rfl, hr⟩ <;> apply memOrd
  all_goals first | decide | (simp [minR] <;> omega)

/-- The borrow formula bounds r at a negative center by the budget. -/
theorem negative_bound {n r t b w : Nat} (hc : Weights.NegativeCenter n r t b)
    (hs : Weights.ordinary n ≤ w) :
    (b = 1 ∧ 2*r ≤ w) ∨ (b = 3 ∧ 2*r ≤ w + 2) := by
  obtain ⟨hb, _, _, ho⟩ := hc
  rcases hb with ⟨rfl,_⟩|⟨rfl,_⟩
  · rw [show 1-1 = 0 by decide, Weights.ordinary_zero] at ho
    omega
  · have hv : Weights.ordinary (3-1) = 2 := by rw [Weights.ordinary_step]; simp
    omega

private theorem negOrd (w P n b r t : Nat)
    (h : Weights.NegativeCenter n r t b) (hw : Weights.ordinary n ≤ w) :
    (-(b : Int), r) ∈ jobs .ordinary w P := by
  have hcost := negative_bound h hw
  rcases h.1 with ⟨rfl, hr⟩ | ⟨rfl, hr⟩ <;> apply memOrd
  all_goals first | decide | (simp [minR] at hcost ⊢ <;> omega)

/-- Above `P - 1` the window of `P` digits no longer depends on r. -/
private theorem posCap (P a r t d : Nat) (hP : 6 ≤ P) (ha : a ≤ 8)
    (ht : t % 2 = 0) (hd : d < P) :
    trit (a + 3^r*t) (r+1+d) =
    trit (a + 3^(min r (P-1))*t) (min r (P-1)+1+d) := by
  induction r with
  | zero => rw [Nat.zero_min]
  | succ r ih =>
    by_cases hr : r < P-1
    · rw [Nat.min_eq_left (show r+1 ≤ P-1 by omega)]
    have hc : 2^a < 3^(r+1) :=
      Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) ha)
        (Nat.lt_of_lt_of_le (by decide : 2^8 < 3^6)
          (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [show r+1+1+d = r+1+d+1 by omega,
        even_step a r t (r+1+d) ht hc (by omega) (by omega),
        show min (r+1) (P-1) = min r (P-1) by omega]
    exact ih

private theorem mulPowParity (r t : Nat) : 3^r*t % 2 = t % 2 := by
  rw [Nat.mul_mod, odd3, Nat.one_mul, Nat.mod_mod]

private theorem pos_excluded (w P : Nat) (hP : 6 ≤ P)
    (checks : ∀ j ∈ jobs .ordinary w P, (build .ordinary j.1 j.2 P).Excluded w)
    (n r t a : Nat) (h : Weights.PositiveCenter n r t a)
    (he : n%2=0) (ht : t%3 ≠ 0) (hw : Weights.ordinary n ≤ w) :
    ¬ Window n r P := by
  intro win
  have ha := h.1
  have hn := h.2.1
  let s := min r (P-1)
  let m := a + 3^s*t
  have hp : t % 2 = 0 := by
    rw [hn, Nat.add_mod, mulPowParity] at he
    omega
  have hme : m % 2 = 0 := by
    unfold m
    rw [Nat.add_mod, mulPowParity, hp]
    omega
  have hwin : Window m s P := by
    intro i hi
    have hd := win i hi
    rw [hn, posCap P a r t i hP (by omega) hp hi] at hd
    exact hd
  have hc : centerFee .ordinary (a : Int) s + Weights.ordinary t = Weights.ordinary n := by
    have fee := pos_fee .ordinary n r t a h
    change centerFee .ordinary (a : Int) _ + Weights.ordinary t = Weights.ordinary n at fee
    exact fee
  have ex := checks ((a : Int),s) (posOrd w P a r (by omega) ha)
  let cost := centerFee .ordinary (a : Int) s
  have hb : cost ≤ w := by unfold cost; omega
  have left : Weights.ordinary t ≤ w-cost := by unfold cost; omega
  exact ex hb _ (reach_pos .ordinary a s t m (w-cost) P hme rfl ht left)
    (clean_of_window .ordinary (a : Int) m s P hwin)

private theorem neg_excluded (w P : Nat)
    (checks : ∀ j ∈ jobs .ordinary w P, (build .ordinary j.1 j.2 P).Excluded w)
    (n r t b : Nat) (h : Weights.NegativeCenter n r t b)
    (he : n%2=0) (ht : t%3 ≠ 0) (hw : Weights.ordinary n ≤ w) :
    ¬ Window n r P := by
  intro win
  have hb := h.1
  have hn := h.2.1
  have fee := neg_fee .ordinary n r t b h
  change centerFee .ordinary (-(b : Int)) (representativeFor .ordinary (-(b : Int)) r)
      + Weights.ordinary (t-1) = Weights.ordinary n at fee
  have hr : representativeFor .ordinary (-(b : Int)) r = r := by
    unfold representativeFor
    rw [if_neg (by decide), if_pos (show -(b : Int) < 0 by omega)]
  rw [hr] at fee
  have ex := checks (-(b : Int), r) (negOrd w P n b r t h hw)
  let cost := centerFee .ordinary (-(b : Int)) r
  have hc : cost ≤ w := by unfold cost; omega
  have left : Weights.ordinary (t-1) ≤ w-cost := by unfold cost; omega
  exact ex hc _ (reach_neg .ordinary b r t n (w-cost) P (by omega) he hn ht left)
    (clean_of_window .ordinary (-(b : Int)) n r P win)

end AnyBudget

/-- The local bound for every decomposition into a center and a tail prime
to 3: a digit 2 lies in positions r+1 through r+P. -/
theorem ordinary_bound_at (w P : Nat) (hP : 6 ≤ P)
    (checks : ∀ j ∈ jobs .ordinary w P, (build .ordinary j.1 j.2 P).Excluded w)
    (n r t : Nat) (he : n%2=0) (ht : t%3 ≠ 0) (hw : Weights.ordinary n ≤ w)
    (hc : (∃ a : Nat, Weights.PositiveCenter n r t a) ∨
          (∃ b : Nat, Weights.NegativeCenter n r t b)) :
    ∃ p : Nat, r < p ∧ p ≤ r+P ∧ trit n p = 2 := by
  apply Classical.byContradiction
  intro h
  have win : Window n r P := by
    intro i hi hit
    exact h ⟨r+1+i, by omega, by omega, hit⟩
  rcases hc with ⟨a, ha⟩ | ⟨b, hb⟩
  · exact AnyBudget.pos_excluded w P hP checks n r t a ha he ht hw win
  · exact AnyBudget.neg_excluded w P checks n r t b hb he ht hw win

/-- The finite checks give the global test at the same budget. -/
theorem ordinary_budget_at (w P : Nat) (hP : 6 ≤ P)
    (checks : ∀ j ∈ jobs .ordinary w P, (build .ordinary j.1 j.2 P).Excluded w) :
    Weights.BudgetTest Weights.ordinary w := by
  intro n hn he hw
  apply Classical.byContradiction
  intro h
  obtain ⟨r,t,ht,hc⟩ := Weights.centers hn h
  obtain ⟨p, _, _, hp⟩ := ordinary_bound_at w P hP checks n r t he ht hw hc
  exact h ⟨p, hp⟩

/-- A passing sweep at the budget `w`: an exponent above 8 without a digit 2
has ternary digit sum above `w`, and at least `w + 2` when `w` is even. -/
theorem ordinary_gt_of_sweep (w P : Nat) (hP : 6 ≤ P)
    (h : sweepAt .ordinary w P = true) {n : Nat}
    (hn : 8 < n) (hx : ¬ Weights.HasTwo n) : w < Weights.ordinary n := by
  apply Nat.lt_of_not_ge
  intro hw
  exact hx (ordinary_budget_at w P hP (excludedAt .ordinary w P h) n hn
    (Weights.even_of_noTwo hx) hw)

theorem ordinary_ge_of_sweep (w P : Nat) (hP : 6 ≤ P) (hw : w % 2 = 0)
    (h : sweepAt .ordinary w P = true) {n : Nat}
    (hn : 8 < n) (hx : ¬ Weights.HasTwo n) : w + 2 ≤ Weights.ordinary n := by
  have hg := ordinary_gt_of_sweep w P hP h hn hx
  have he := Weights.even_of_noTwo hx
  have hp := Weights.ordinary_parity n
  omega

/-- The same statement with the digit 2 as the conclusion and no named
predicates: every exponent above 8 with digit sum at most `w + 1` works. -/
theorem hasTwo_of_sweep (w P : Nat) (hP : 6 ≤ P) (hw : w % 2 = 0)
    (h : sweepAt .ordinary w P = true) (n : Nat)
    (hn : 8 < n) (hs : Weights.ordinary n ≤ w + 1) :
    ∃ p : Nat, (2^n / 3^p) % 3 = 2 := by
  apply Classical.byContradiction
  intro hx
  have := ordinary_ge_of_sweep w P hP hw h hn hx
  omega

end Erdos406.Sparse
