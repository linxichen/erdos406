import Erdos406.Rows.Batch0
import Erdos406.Rows.Batch1
import Erdos406.Rows.Batch2
import Erdos406.Rows.Batch3
import Erdos406.Rows.Batch4
import Erdos406.Rows.Batch5
import Erdos406.Rows.Batch6
import Erdos406.Rows.Batch7

namespace Erdos406

/-- Each row is computed by the kernel, including the two exceptional triples. -/
theorem rows : ∀ i : Nat, i ≤ 31 → row i = true
  | 0, _ => row0
  | 1, _ => row1
  | 2, _ => row2
  | 3, _ => row3
  | 4, _ => row4
  | 5, _ => row5
  | 6, _ => row6
  | 7, _ => row7
  | 8, _ => row8
  | 9, _ => row9
  | 10, _ => row10
  | 11, _ => row11
  | 12, _ => row12
  | 13, _ => row13
  | 14, _ => row14
  | 15, _ => row15
  | 16, _ => row16
  | 17, _ => row17
  | 18, _ => row18
  | 19, _ => row19
  | 20, _ => row20
  | 21, _ => row21
  | 22, _ => row22
  | 23, _ => row23
  | 24, _ => row24
  | 25, _ => row25
  | 26, _ => row26
  | 27, _ => row27
  | 28, _ => row28
  | 29, _ => row29
  | 30, _ => row30
  | 31, _ => row31
  | _+32, h => by omega

end Erdos406
