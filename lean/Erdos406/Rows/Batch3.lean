import Erdos406.Finite

namespace Erdos406
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem row3 : row 3 = true := by decide +kernel
theorem row11 : row 11 = true := by decide +kernel
theorem row19 : row 19 = true := by decide +kernel
theorem row27 : row 27 = true := by decide +kernel

end Erdos406
