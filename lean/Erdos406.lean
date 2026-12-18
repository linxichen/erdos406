import Erdos406.Triple
import Erdos406.Results
import Erdos406.Local160

/-!
# Erdős 406

The default target has no native-decide dependencies. The middle-index
theorem has no finite-search hypotheses. The two sparse-exponent results
are conditional on Boolean sweeps in this target. The optional verifier
discharges those hypotheses in separate modules.
-/

namespace Erdos406

/-- Plain mathematical statement, independent of names used by the checker. -/
theorem middleIndexBound (i j l : Nat) (hi : i ≤ j) (hj : j ≤ l)
    (h2 : 3^i + 3^j + 3^l - 1 ≠ 2)
    (h8 : 3^i + 3^j + 3^l - 1 ≠ 8) :
    ∃ p ≤ j+25, (2^(3^i + 3^j + 3^l - 1) / 3^p) % 3 = 2 :=
  threePowers i j l hi hj h2 h8

/-- For the family with n > 8, 25 is the smallest possible constant. -/
theorem optimalConstant (C : Nat) :
    (∀ i j l : Nat, i ≤ j → j ≤ l → 8 < 3^i + 3^j + 3^l - 1 →
      ∃ p ≤ j + C, (2^(3^i + 3^j + 3^l - 1) / 3^p) % 3 = 2) ↔ 25 ≤ C := by
  constructor
  · exact sharpLowerBound C
  · intro h i j l hij hjl hn
    obtain ⟨p,hp,hh⟩ := middleIndexBound i j l hij hjl (by omega) (by omega)
    exact ⟨p,by omega,hh⟩

end Erdos406
