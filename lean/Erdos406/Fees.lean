import Erdos406.Centers
import Erdos406.CapWindow

namespace Erdos406.Sparse

private theorem balanced_two : Weights.balanced 2 = 2 := by
  rw [Weights.balanced_step 2, Weights.balanced_step 1]
  simp

private theorem balanced_eight : Weights.balanced 8 = 2 := by
  rw [Weights.balanced_step 8, Weights.balanced_step 3, Weights.balanced_step 1]
  simp

private theorem ordinary_two : Weights.ordinary 2 = 2 := by
  rw [Weights.ordinary_step 2]; simp

private theorem ordinary_eight : Weights.ordinary 8 = 4 := by
  rw [Weights.ordinary_step 8, ordinary_two]

/-- Positive centers have the same cost for every representative. -/
theorem pos_fee (kind : Mode) (n r t a : Nat) (h : Weights.PositiveCenter n r t a) :
    centerFee kind (a : Int) (representativeFor kind (a : Int) r) +
      (if kind == .balanced then Weights.balanced t else Weights.ordinary t) =
      (if kind == .balanced then Weights.balanced n else Weights.ordinary n) := by
  obtain ⟨ha,_,hb,ho⟩ := h
  rw [hb, ho]
  rcases ha with ⟨rfl|rfl,_⟩|⟨rfl,_⟩ <;> cases kind <;>
    simp [centerFee, balanced_two, balanced_eight, ordinary_two, ordinary_eight] <;> rfl

/-- At a negative center the ordinary cost uses the original r and a borrow
from the high part. The balanced center costs one at every representative. -/
theorem neg_fee (kind : Mode) (n r t b : Nat) (h : Weights.NegativeCenter n r t b) :
    centerFee kind (-(b : Int)) (representativeFor kind (-(b : Int)) r) +
      (if kind == .balanced then Weights.balanced t else Weights.ordinary (t-1)) =
      (if kind == .balanced then Weights.balanced n else Weights.ordinary n) := by
  obtain ⟨hb,_,hw,ho⟩ := h
  rw [hw, ho]
  rcases hb with ⟨rfl,_⟩|⟨rfl,_⟩ <;> cases kind <;>
    simp [centerFee, representativeFor, ordinary_two] <;> rfl

end Erdos406.Sparse
