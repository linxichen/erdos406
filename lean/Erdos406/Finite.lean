import Erdos406.Shift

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
