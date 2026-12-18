import Erdos406.Sparse

namespace Erdos406.Sparse

/-- No search log is trusted. Recompute both the coherence condition
    and the number of surviving prefixes from the Lean definitions. -/
def checkJob (kind : Mode) (p : Nat) (j : Int × Nat) : Bool :=
  let i := build kind j.1 j.2 p
  coherent i.modulus i.frames && i.total kind.budget == 0

def sweep (kind : Mode) (p : Nat) : Bool :=
  (jobs kind kind.budget p).all (checkJob kind p)

def chunk (kind : Mode) (p start len : Nat) : Bool :=
  (((jobs kind kind.budget p).drop start).take len).all (checkJob kind p)

theorem join (kind : Mode) (p start left right : Nat)
    (hl : chunk kind p start left = true)
    (hr : chunk kind p (start+left) right = true) :
    chunk kind p start (left+right) = true := by
  unfold chunk at *
  rw [List.take_add, List.drop_drop, List.all_append, hl, hr]
  rfl

theorem finish (kind : Mode) (p len : Nat)
    (hn : (jobs kind kind.budget p).length = len)
    (h : chunk kind p 0 len = true) : sweep kind p = true := by
  unfold chunk at h
  rw [List.drop_zero, ← hn, List.take_length] at h
  exact h

theorem excluded (kind : Mode) (p : Nat) (h : sweep kind p = true) :
    ∀ j ∈ jobs kind kind.budget p, (build kind j.1 j.2 p).Excluded kind.budget := by
  intro j hj
  have h1 := List.all_eq_true.mp h j hj
  simp only [checkJob, Bool.and_eq_true, beq_iff_eq] at h1
  exact Instance.excluded_of_total_zero _ _ h1.1 h1.2

end Erdos406.Sparse
