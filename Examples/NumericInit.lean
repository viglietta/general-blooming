import NumericTransfer
import NumericCert13
import NumericCert16

noncomputable section
namespace SmallLock
open SaddleShell

namespace Ex13

theorem initial :
    0 < scale ∧ ∃ i ∈ Set.Ioo (0:ℝ) 1, ∃ j ∈ Set.Ioo (0:ℝ) 1,
      LockInit (scaled scale (fold 7))
        (mix3 (scaled scale (fold 7)) (scaled scale (fold 2)) i)
        (mix3 (scaled scale (fold 7)) (scaled scale (fold 3)) j)
        (scaled scale (fold 8)) (scaled scale (fold 1)) (scaled scale (fold 0))
        (scaled scale (fold 6)) (scaled scale (fold 4)) (scaled scale (fold 5)) :=
  Numeric.test_valid numeric_check

end Ex13

namespace Ex16

theorem initial :
    0 < scale ∧ ∃ i ∈ Set.Ioo (0:ℝ) 1, ∃ j ∈ Set.Ioo (0:ℝ) 1,
      LockInit (scaled scale (fold 7))
        (mix3 (scaled scale (fold 7)) (scaled scale (fold 2)) i)
        (mix3 (scaled scale (fold 7)) (scaled scale (fold 3)) j)
        (scaled scale (fold 8)) (scaled scale (fold 1)) (scaled scale (fold 0))
        (scaled scale (fold 6)) (scaled scale (fold 4)) (scaled scale (fold 5)) :=
  Numeric.test_valid numeric_check

end Ex16

end SmallLock

