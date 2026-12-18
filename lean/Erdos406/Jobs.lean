import Erdos406.CapWindow
import Erdos406.Centers

namespace Erdos406.Sparse

private theorem memJobs (kind : Mode) (a : Int) (r : Nat)
    (ha : a ∈ centers) (hlo : minR a ≤ r)
    (hhi : r ≤ match kind with
      | .balanced => 161
      | .ordinary => if a < 0 then (18 + (if a == -3 then 2 else 0)) / 2 else 159) :
    (a, r) ∈ jobs kind kind.budget 160 := by
  unfold jobs
  refine List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨r, ?_, rfl⟩⟩
  rw [List.mem_range'_1]
  refine ⟨hlo, ?_⟩
  cases kind <;> simp only [Mode.budget, show 160-1=159 by decide] at * <;> omega


private theorem ord_ne_bal : (Mode.ordinary == Mode.balanced) = false := by decide
private theorem bal_eq_bal : (Mode.balanced == Mode.balanced) = true := by decide

/-- All nonnegative centers are covered by the enumerated parameter list. -/
theorem pos_job (kind : Mode) (n r t a : Nat) (h : Weights.PositiveCenter n r t a) :
    ((a : Int), representativeFor kind (a : Int) r) ∈ jobs kind kind.budget 160 := by
  rcases h.1 with ⟨rfl|rfl, hr⟩ | ⟨rfl, hr⟩ <;> apply memJobs
  all_goals first | decide | cases kind <;>
      simp [ord_ne_bal, bal_eq_bal, minR, representativeFor, Stability.representative] <;> omega

/-- For negative ordinary centers, the weight budget bounds r directly. -/
theorem neg_job (kind : Mode) (n r t b : Nat) (h : Weights.NegativeCenter n r t b)
    (hw : (if kind == .balanced then Weights.balanced n else Weights.ordinary n) ≤ kind.budget) :
    (-(b : Int), representativeFor kind (-(b : Int)) r) ∈ jobs kind kind.budget 160 := by
  have hcost : kind = .ordinary → (b = 1 ∧ r ≤ 9) ∨ (b = 3 ∧ r ≤ 10) := by
    rintro rfl
    exact Weights.negative_bound h hw
  rcases h.1 with ⟨rfl, hr⟩ | ⟨rfl, hr⟩ <;> apply memJobs
  all_goals first | decide | cases kind <;>
      simp [ord_ne_bal, bal_eq_bal, minR, representativeFor, Stability.representative] at hcost ⊢ <;>
      omega

end Erdos406.Sparse
