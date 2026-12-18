import Erdos406.Finite

namespace Erdos406
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem row5 : row 5 = true := by decide +kernel
theorem row13 : row 13 = true := by decide +kernel
theorem row21 : row 21 = true := by decide +kernel
theorem row29 : row 29 = true := by decide +kernel

end Erdos406
