import NumericCheck
import LockData16

namespace SmallLock.Ex16

set_option maxHeartbeats 2000000 in
theorem numeric_check : Numeric.Test scale (fold 7) (fold 2) (fold 3) (fold 8) (fold 1)
    (fold 0) (fold 6) (fold 4) (fold 5) := by decide +kernel

end SmallLock.Ex16

