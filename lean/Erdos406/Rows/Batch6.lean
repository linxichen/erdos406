import Erdos406.Finite

namespace Erdos406
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem row6 : row 6 = true := by decide +kernel
theorem row14 : row 14 = true := by decide +kernel
theorem row22 : row 22 = true := by decide +kernel
theorem row30 : row 30 = true := by decide +kernel

end Erdos406
