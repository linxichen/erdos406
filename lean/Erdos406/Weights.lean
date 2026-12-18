import Std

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
