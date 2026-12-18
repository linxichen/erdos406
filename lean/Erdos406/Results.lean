import Erdos406.Reduction
import Erdos406.Local122

namespace Erdos406.Sparse

theorem ordinary20_at122 (h : sweep .ordinary 122 = true) {n : Nat}
    (hn : 8 < n) (hx : ¬ Weights.HasTwo n) : 20 ≤ Weights.ordinary n :=
  Weights.ordinary_ge20 (ordinary122_budget (excluded .ordinary 122 h)) hn hx

end Erdos406.Sparse
