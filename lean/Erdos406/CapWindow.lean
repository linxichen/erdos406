import Erdos406.Window
import Erdos406.Stability

namespace Erdos406.Sparse

/-- For the negative ordinary centers the cost itself bounds r.
    The remaining cases use the one- or two-step stabilization law. -/
def representativeFor (kind : Mode) (a : Int) (r : Nat) : Nat :=
  if kind == .balanced then Stability.representative r else if a < 0 then r else min r 159

private theorem parityPowMul (r t : Nat) : 3^r*t % 2 = t % 2 := by
  rw [Nat.mul_mod, Nat.pow_mod]
  change 1^r % 2 * (t%2) % 2 = t%2
  rw [Nat.one_pow, show 1%2=1 by decide, Nat.one_mul, Nat.mod_mod]

theorem capPositive (kind : Mode) (r t a n : Nat)
    (ha : a = 0 ∨ a = 2 ∨ a = 8) (hn : n = a + 3^r*t)
    (he : n % 2 = 0) (hw : Window n r 160) :
    let s := representativeFor kind (a : Int) r
    (a + 3^s*t) % 2 = 0 ∧ Window (a + 3^s*t) s 160 := by
  subst n
  let s := representativeFor kind (a : Int) r
  have ht : t % 2 = 0 := by
    rw [Nat.add_mod, parityPowMul] at he
    omega
  have hmin : min s 159 = min r 159 := by
    unfold s representativeFor Stability.representative
    split <;> try split
    all_goals omega
  constructor
  · rw [Nat.add_mod, parityPowMul, ht]
    omega
  · intro i hi
    have h := hw i hi
    rw [Stability.windowPos a r t i (by omega) ht hi] at h
    rw [Stability.windowPos a s t i (by omega) ht hi, hmin]
    exact h

theorem capNegative (kind : Mode) (r t b n : Nat)
    (hb : b = 1 ∨ b = 3) (hr : 2 ≤ r) (hn : n + b = 3^r*t)
    (he : n % 2 = 0) (hw : Window n r 160) :
    let s := representativeFor kind (-(b : Int)) r
    ∃ n', n' + b = 3^s*t ∧ n' % 2 = 0 ∧ Window n' s 160 := by
  have ht : t % 2 = 1 := by
    have hm := parityPowMul r t
    rw [← hn] at hm
    omega
  have ht' : 0 < t := by omega
  let s := representativeFor kind (-(b : Int)) r
  have hs : s = Stability.representative r ∨ s = r := by
    unfold s representativeFor
    split
    · exact Or.inl rfl
    · rw [if_pos (show -(b : Int) < 0 by omega)]
      exact Or.inr rfl
  have hs' : 2 ≤ s := by unfold Stability.representative at hs; omega
  have hl : 3 ≤ 3^s*t :=
    Nat.le_trans (Nat.le_self_pow (show s ≠ 0 by omega) 3)
      (Nat.le_mul_of_pos_right _ ht')
  refine ⟨3^s*t - b, Nat.sub_add_cancel (show b ≤ 3^s*t by omega), ?_, ?_⟩
  · have hm := parityPowMul s t
    omega
  · intro i hi
    have h := hw i hi
    rw [show n = 3^r*t - b by omega] at h
    change trit (3^s*t - b) (s+1+i) ≠ 2
    rcases hs with hs|hs
    · rw [hs, ← Stability.windowNeg b r t i hb ht hi]
      exact h
    · rw [hs]
      exact h

end Erdos406.Sparse
