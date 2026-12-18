import Erdos406.Chunks
import Erdos406.Jobs
import Erdos406.Fees
import Erdos406.Paths

namespace Erdos406.Sparse

/-- If the finite sweep passes, its exclusions cover *all* exponents in
    the budget. The hypothesis here is the actual Boolean calculation. -/
theorem reduction (kind : Mode) (runOK : sweep kind 160 = true) :
    Weights.BudgetTest
      (fun n => if kind == .balanced then Weights.balanced n else Weights.ordinary n)
      kind.budget := by
  intro n hn he hw
  apply Classical.byContradiction
  intro hx
  have checks := excluded kind 160 runOK
  obtain ⟨r, t, ht, hc⟩ := Weights.centers hn hx
  have hwin := window_of_noTwo n r 160 hx
  rcases hc with ⟨a,ha⟩ | ⟨b,hb⟩
  · have hd := ha.1
    have hh := capPositive kind r t a n (by omega) ha.2.1 he hwin
    let s := representativeFor kind (a : Int) r
    let c := centerFee kind (a : Int) s
    have hcost : c + (if kind == .balanced then Weights.balanced t
        else Weights.ordinary t) ≤ kind.budget :=
      Nat.le_trans (Nat.le_of_eq (pos_fee kind n r t a ha)) hw
    have hpath := reach_pos kind a s t (a+3^s*t) (kind.budget-c) 160
      hh.1 rfl ht (by omega)
    have hcheck := checks _ (pos_job kind n r t a ha)
    have hc : c ≤ kind.budget := by omega
    exact hcheck hc _ hpath (clean_of_window kind (a : Int) _ _ _ hh.2)
  · have hd := hb.1
    obtain ⟨n', hform, he', hw'⟩ :=
      capNegative kind r t b n (by omega) (by omega) hb.2.1 he hwin
    let s := representativeFor kind (-(b : Int)) r
    let c := centerFee kind (-(b : Int)) s
    have hcost : c + (if kind == .balanced then Weights.balanced t
        else Weights.ordinary (t-1)) ≤ kind.budget :=
      Nat.le_trans (Nat.le_of_eq (neg_fee kind n r t b hb)) hw
    have hpath := reach_neg kind b s t n' (kind.budget-c) 160
      (by omega) he' hform ht (by omega)
    have hcheck := checks _ (neg_job kind n r t b hb hw)
    have hc : c ≤ kind.budget := by omega
    exact hcheck hc _ hpath (clean_of_window kind (-(b : Int)) _ _ _ hw')

theorem signed18 (h : sweep .balanced 160 = true) {n : Nat}
    (hn : 8 < n) (hx : ¬ Weights.HasTwo n) (pos neg : List Nat)
    (he : n + Weights.powSum neg = Weights.powSum pos) :
    18 ≤ pos.length + neg.length :=
  Weights.signed_ge18 (reduction .balanced h) hn hx pos neg he

theorem balanced18 (h : sweep .balanced 160 = true) {n : Nat}
    (hn : 8 < n) (hx : ¬ Weights.HasTwo n) : 18 ≤ Weights.balanced n :=
  Weights.balanced_ge18 (reduction .balanced h) hn hx

theorem ordinary20 (h : sweep .ordinary 160 = true) {n : Nat}
    (hn : 8 < n) (hx : ¬ Weights.HasTwo n) : 20 ≤ Weights.ordinary n :=
  Weights.ordinary_ge20 (reduction .ordinary h) hn hx

end Erdos406.Sparse
