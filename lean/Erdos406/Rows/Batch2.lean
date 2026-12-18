import Erdos406.Finite

namespace Erdos406
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem row2 : row 2 = true := by decide +kernel
theorem row10 : row 10 = true := by decide +kernel
theorem row18 : row 18 = true := by decide +kernel
theorem row26 : row 26 = true := by decide +kernel

end Erdos406
