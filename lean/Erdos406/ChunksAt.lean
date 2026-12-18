import Erdos406.Sparse

/-!
The sweep of `Chunks.lean` with the budget as an argument. This module
imports only the search, so that the generated proof blocks stay small.
-/

namespace Erdos406.Sparse

/-- `checkJob` with the budget as an argument instead of `Mode.budget`. -/
def checkJobAt (kind : Mode) (w p : Nat) (j : Int × Nat) : Bool :=
  let i := build kind j.1 j.2 p
  coherent i.modulus i.frames && i.total w == 0

def sweepAt (kind : Mode) (w p : Nat) : Bool :=
  (jobs kind w p).all (checkJobAt kind w p)

def chunkAt (kind : Mode) (w p start len : Nat) : Bool :=
  (((jobs kind w p).drop start).take len).all (checkJobAt kind w p)

theorem joinAt (kind : Mode) (w p start left right : Nat)
    (hl : chunkAt kind w p start left = true)
    (hr : chunkAt kind w p (start+left) right = true) :
    chunkAt kind w p start (left+right) = true := by
  unfold chunkAt at *
  rw [List.take_add, List.drop_drop, List.all_append, hl, hr]
  rfl

theorem finishAt (kind : Mode) (w p len : Nat)
    (hn : (jobs kind w p).length = len)
    (h : chunkAt kind w p 0 len = true) : sweepAt kind w p = true := by
  unfold chunkAt at h
  rw [List.drop_zero, ← hn, List.take_length] at h
  exact h

theorem excludedAt (kind : Mode) (w p : Nat) (h : sweepAt kind w p = true) :
    ∀ j ∈ jobs kind w p, (build kind j.1 j.2 p).Excluded w := by
  intro j hj
  have h1 := List.all_eq_true.mp h j hj
  simp only [checkJobAt, Bool.and_eq_true, beq_iff_eq] at h1
  exact Instance.excluded_of_total_zero _ _ h1.1 h1.2

end Erdos406.Sparse
