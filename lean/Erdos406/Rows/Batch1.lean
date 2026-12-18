import Erdos406.Finite

namespace Erdos406
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem row1 : row 1 = true := by decide +kernel
theorem row9 : row 9 = true := by decide +kernel
theorem row17 : row 17 = true := by decide +kernel
theorem row25 : row 25 = true := by decide +kernel

end Erdos406
