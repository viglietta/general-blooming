import DividerFamily
import DividerPoseGuard
import MountHinge
noncomputable section
namespace FreeNet.Distributed.Twelve
open SaddleMount SaddleMount.GuardChord SaddlePolygon
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r : ℝ}

namespace Board
variable {Z : Scheme I} (B : Board Z r)
def model (l : Row I) (k : Col I) := Pair.mount r (B.row l).i (B.col k).i (B.row l).A (B.col k).A
    (fstBand (entry I l k)) (sndBand (entry I l k)) ((entry I l k).isSome || decide (Z.P.guard l k))

def Bounds : Prop :=
  ∀ (l : Row I) (k : Col I) {y z u w : ℝ},
    (y,z) ∈ convexHull ℝ (B.generators (.inl l)) →
    (u,w) ∈ convexHull ℝ (B.generators (.inr k)) →
    let p := B.model l k
    p.Extents r y z u w ∧ 0 ≤ p.depthL r y z ∧ p.depthL r y z ≤ 2/r^3 ∧
    0 ≤ p.depthR r u w ∧ p.depthR r u w ≤ 2/r^3 ∧ (Z.P.guard l k → p.GuardExtents r y z u w)

end Board
end FreeNet.Distributed.Twelve
