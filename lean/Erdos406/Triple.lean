import Erdos406.Tables
import Erdos406.ScaleOdd
import Erdos406.ScaleEven
import Erdos406.Witness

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
