import Erdos406.Finite

namespace Erdos406
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem row7 : row 7 = true := by decide +kernel
theorem row15 : row 15 = true := by decide +kernel
theorem row23 : row 23 = true := by decide +kernel
theorem row31 : row 31 = true := by decide +kernel

end Erdos406
