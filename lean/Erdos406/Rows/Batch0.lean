import Erdos406.Finite

namespace Erdos406
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem row0 : row 0 = true := by decide +kernel
theorem row8 : row 8 = true := by decide +kernel
theorem row16 : row 16 = true := by decide +kernel
theorem row24 : row 24 = true := by decide +kernel

end Erdos406
