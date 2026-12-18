import Erdos406.Finite

namespace Erdos406
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem row4 : row 4 = true := by decide +kernel
theorem row12 : row 12 = true := by decide +kernel
theorem row20 : row 20 = true := by decide +kernel
theorem row28 : row 28 = true := by decide +kernel

end Erdos406
