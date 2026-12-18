import Erdos406.Sparse
import Erdos406.Power
import Erdos406.Weights

namespace Erdos406.Sparse

/-- The p ternary digits of 2^n starting at position r+1 contain no 2. -/
def Window (n r p : Nat) : Prop := ∀ i : Nat, i < p → trit n (r+1+i) ≠ 2

theorem window_of_noTwo (n r p : Nat) (h : ¬ Weights.HasTwo n) :
    Window n r p := by
  intro i _ he
  exact h ⟨r+1+i, he⟩

/-- The frames inspect all and only the specified powers of three. -/
private theorem clean_iff_frames (m : Nat) (kind : Mode) (p s u v : Nat)
    (zeroOK borrow : Bool) (z : Nat) :
    Clean (buildFrames m kind p (3^s) u v zeroOK borrow) z ↔
      ∀ i : Nat, i < p → z / 3^(s+i) % 3 ≠ 2 := by
  induction p generalizing s u v zeroOK borrow with
  | zero => simp [Clean, buildFrames]
  | succ p ih =>
    rw [buildFrames, ← Nat.pow_succ]
    constructor
    · intro hc i hi
      cases i with
      | zero =>
        exact hc _ (List.mem_cons_self ..)
      | succ i =>
        have tail := (ih (s+1) (cubeMod m u) (cubeMod m v) true false).mp
          (fun f hf => hc f (List.mem_cons_of_mem _ hf))
        rw [show s+i.succ = s+1+i by omega]
        exact tail i (by omega)
    · intro hc f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact hc 0 (by omega)
      · refine (ih (s+1) (cubeMod m u) (cubeMod m v) true false).mpr ?_ f hf
        intro i hi
        rw [show s+1+i = s+(i+1) by omega]
        exact hc (i+1) (by omega)

/-- The complete residue satisfies the executable frame predicate exactly
    when the corresponding actual power has a clean window. -/
theorem clean_iff_window (kind : Mode) (a : Int) (n r p : Nat) :
    Clean (build kind a r p).frames (2^n % (build kind a r p).modulus) ↔
      Window n r p := by
  simp only [build, clean_iff_frames, Window]
  have shift : r+1+p = r+p+1 := by omega
  rw [shift]
  constructor <;> intro h i hi
  · have ht := h i hi
    rw [trit_mod_window _ _ _ (show r+1+i ≤ r+p by omega)] at ht
    exact ht
  · rw [trit_mod_window _ _ _ (show r+1+i ≤ r+p by omega)]
    exact h i hi

theorem clean_of_window (kind : Mode) (a : Int) (n r p : Nat) (h : Window n r p) :
    Clean (build kind a r p).frames (2^n % (build kind a r p).modulus) :=
  (clean_iff_window kind a n r p).mpr h

end Erdos406.Sparse
