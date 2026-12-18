import Erdos406.Fees
import Erdos406.Paths
import Erdos406.Witness

/-!
# Ordinary digit sum and the sharp local offset 122

These theorems use an explicit hypothesis for each of the 375 finite jobs at
precision 122. The same jobs certify the ordinary digit sum lower bound, so
there is no need to evaluate a separate 160-digit ordinary search.
-/

namespace Erdos406.Sparse

theorem ordinary122_jobs : (jobs .ordinary 18 122).length = 375 := by decide +kernel

private theorem mem122 (a : Int) (r : Nat) (ha : a ∈ centers) (hlo : minR a ≤ r)
    (hhi : r ≤ if a < 0 then (18 + (if a == -3 then 2 else 0)) / 2 else 121) :
    (a,r) ∈ jobs .ordinary 18 122 := by
  unfold jobs
  refine List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨r, ?_, rfl⟩⟩
  rw [List.mem_range'_1]
  refine ⟨hlo, ?_⟩
  simp only [show 122-1=121 by decide]
  omega

private theorem pos122 (a r : Nat)
    (ha : (a = 0 ∨ a = 2) ∧ 2 ≤ r ∨ a = 8 ∧ 3 ≤ r) :
    ((a : Int), min r 121) ∈ jobs .ordinary 18 122 := by
  rcases ha with ⟨rfl|rfl, hr⟩ | ⟨rfl, hr⟩ <;> apply mem122
  all_goals first | decide | simp [minR] <;> omega

private theorem neg122 (n b r t : Nat)
    (h : Weights.NegativeCenter n r t b) (hw : Weights.ordinary n ≤ 18) :
    (-(b : Int), r) ∈ jobs .ordinary 18 122 := by
  have hcost := Weights.negative_bound h hw
  rcases h.1 with ⟨rfl, hr⟩ | ⟨rfl, hr⟩ <;> apply mem122
  all_goals first | decide | simp [minR] at hcost ⊢ <;> omega

private theorem pos122_cap (a r t d : Nat) (ha : a ≤ 8) (ht : t % 2 = 0) (hd : d < 122) :
    trit (a + 3^r*t) (r+1+d) =
    trit (a + 3^(min r 121)*t) (min r 121+1+d) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    by_cases hr : r < 121
    · rw [Nat.min_eq_left (show r+1 ≤ 121 by omega)]
    have hc : 2^a < 3^(r+1) :=
      Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) ha)
        (Nat.lt_of_lt_of_le (by decide : 2^8 < 3^6)
          (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [show r+1+1+d = r+1+d+1 by omega,
        even_step a r t (r+1+d) ht hc (by omega) (by omega),
        show min (r+1) 121 = min r 121 by omega]
    exact ih

private theorem mulPowParity (r t : Nat) : 3^r*t % 2 = t % 2 := by
  rw [Nat.mul_mod, odd3, Nat.one_mul, Nat.mod_mod]

private theorem pos122_excluded
    (checks : ∀ j ∈ jobs .ordinary 18 122, (build .ordinary j.1 j.2 122).Excluded 18)
    (n r t a : Nat) (h : Weights.PositiveCenter n r t a)
    (he : n%2=0) (ht : t%3 ≠ 0) (hw : Weights.ordinary n ≤ 18) :
    ¬ Window n r 122 := by
  intro win
  have ha := h.1
  have hn := h.2.1
  let s := min r 121
  let m := a + 3^s*t
  have hp : t % 2 = 0 := by
    rw [hn, Nat.add_mod, mulPowParity] at he
    omega
  have hme : m % 2 = 0 := by
    unfold m
    rw [Nat.add_mod, mulPowParity, hp]
    omega
  have hwin : Window m s 122 := by
    intro i hi
    have hd := win i hi
    rw [hn, pos122_cap a r t i (by omega) hp hi] at hd
    exact hd
  have hc : centerFee .ordinary (a : Int) s + Weights.ordinary t = Weights.ordinary n := by
    have fee := pos_fee .ordinary n r t a h
    change centerFee .ordinary (a : Int) _ + Weights.ordinary t = Weights.ordinary n at fee
    exact fee
  have ex := checks ((a : Int),s) (pos122 a r ha)
  let cost := centerFee .ordinary (a : Int) s
  have hb : cost ≤ 18 := by unfold cost; omega
  have left : Weights.ordinary t ≤ 18-cost := by unfold cost; omega
  exact ex hb _ (reach_pos .ordinary a s t m (18-cost) 122 hme rfl ht left)
    (clean_of_window .ordinary (a : Int) m s 122 hwin)

private theorem neg122_excluded
    (checks : ∀ j ∈ jobs .ordinary 18 122, (build .ordinary j.1 j.2 122).Excluded 18)
    (n r t b : Nat) (h : Weights.NegativeCenter n r t b)
    (he : n%2=0) (ht : t%3 ≠ 0) (hw : Weights.ordinary n ≤ 18) :
    ¬ Window n r 122 := by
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
  have ex := checks (-(b : Int), r) (neg122 n b r t h hw)
  let cost := centerFee .ordinary (-(b : Int)) r
  have hc : cost ≤ 18 := by unfold cost; omega
  have left : Weights.ordinary (t-1) ≤ 18-cost := by unfold cost; omega
  exact ex hc _ (reach_neg .ordinary b r t n (18-cost) 122 (by omega) he hn ht left)
    (clean_of_window .ordinary (-(b : Int)) n r 122 win)

/-- The complete local upper bound, for every valid decomposition into a
center and a tail prime to 3. The digit is in positions r+1 through r+122. -/
theorem ordinary122_bound
    (checks : ∀ j ∈ jobs .ordinary 18 122, (build .ordinary j.1 j.2 122).Excluded 18)
    (n r t : Nat) (he : n%2=0) (ht : t%3 ≠ 0) (hw : Weights.ordinary n ≤ 18)
    (hc : (∃ a : Nat, Weights.PositiveCenter n r t a) ∨
          (∃ b : Nat, Weights.NegativeCenter n r t b)) :
    ∃ p : Nat, r < p ∧ p ≤ r+122 ∧ trit n p = 2 := by
  apply Classical.byContradiction
  intro h
  have win : Window n r 122 := by
    intro i hi hit
    exact h ⟨r+1+i, by omega, by omega, hit⟩
  rcases hc with ⟨a, ha⟩ | ⟨b, hb⟩
  · exact pos122_excluded checks n r t a ha he ht hw win
  · exact neg122_excluded checks n r t b hb he ht hw win

/-- The same finite checks suffice for the global ordinary budget test. -/
theorem ordinary122_budget
    (checks : ∀ j ∈ jobs .ordinary 18 122, (build .ordinary j.1 j.2 122).Excluded 18) :
    Weights.BudgetTest Weights.ordinary 18 := by
  intro n hn he hw
  apply Classical.byContradiction
  intro h
  obtain ⟨r,t,ht,hc⟩ := Weights.centers hn h
  obtain ⟨p, _, _, hp⟩ := ordinary122_bound checks n r t he ht hw hc
  exact h ⟨p, hp⟩

/-- At center zero the upper bound matches the unconditional witness with
valuation 26 and first 2 at position 148. -/
theorem ordinary122_sharp
    (checks : ∀ j ∈ jobs .ordinary 18 122, (build .ordinary j.1 j.2 122).Excluded 18) :
    ZeroCenterBound Weights.ordinary 18 122 ∧
      ∀ C, ZeroCenterBound Weights.ordinary 18 C → 122 ≤ C := by
  refine ⟨?_, ordinaryOffsetLowerBound⟩
  intro n r _ he h27 hd hnd hw
  have hr : 3 ≤ r := by
    apply Nat.le_of_not_lt
    intro h
    exact hnd (Nat.dvd_trans (Nat.pow_dvd_pow 3 (show r+1 ≤ 3 by omega))
      (Nat.dvd_of_mod_eq_zero h27))
  obtain ⟨t, et⟩ := hd
  have ht : t%3 ≠ 0 := by
    intro hz
    exact hnd (by
      rw [et, Nat.pow_succ]
      exact Nat.mul_dvd_mul_left _ (Nat.dvd_of_mod_eq_zero hz))
  have hc : Weights.PositiveCenter n r t 0 :=
    Weights.positive_center (by omega) (by rw [Nat.zero_add]; exact et)
  obtain ⟨p,_,hp,hit⟩ := ordinary122_bound checks n r t he ht hw (.inl ⟨0,hc⟩)
  exact ⟨p,hp,hit⟩

end Erdos406.Sparse
