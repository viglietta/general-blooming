import AxisActual
import AxisGap

noncomputable section
namespace TriangleTree.Book.Jacket.Repaired
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FanSample Attach Comparisons Comparisons.Wing
open Clear.Order.Layout (build realized spine)
open Growth Growth.Cover Output Casing CutBook AxisChart
open SaddleShell (Point)
open SaddleKin (coords)
open scoped Classical
set_option maxHeartbeats 520000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {k : ℕ} (I : SingleCut.Instance k)

open SaddleMount.ExplicitNormal SaddleMount.EffectivePlane
open SaddleMount.TrianglePair.Approx
open TriangleTree.Deform


def locatedAt (Q : Points I) := backward (system I) ∘ (lift ∘ Q)

end TriangleTree.Book.Jacket.Repaired
end
