import SolverSampleChain
import SolverFanReach

noncomputable section
namespace TriangleTree.FanSample
open SaddleKin Crossing
open scoped Classical
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512

def rightSide (d : Side) : Bool := match d with
  | .left => false
  | .right => true

def view (d : Side) (A P : V) : V :=
  ⟨d.X P - d.X A, d.Y P - d.Y A, d.base P.z - d.base A.z⟩

theorem signed_view (d : Side) (A P : V) :
    Blade.signed (rightSide d) (coords P - coords A) = view d A P := by
  cases d
  · rfl
  · ext <;> simp [Blade.signed,rightSide,coords,view,Side.X,Side.Y,Side.base]
    ring

theorem Chart.ray {m : ℕ} (C : Chart m) (i : ℕ) :
    C.chain.pose.ray (rightSide C.side) i =
      view C.side C.apex (C.sample (Blade.slot m i)) :=
  signed_view _ _ _

theorem along_axis {d : Side} {a i K b : ℝ} {A P : V}
    (u : d.plane i a K b A) (v : d.plane i a K b P) :
    (view d A P).x = alpha a K b * (view d A P).y + a * (view d A P).z := by
  cases d <;> simp only [Side.plane,leftPlane,rightPlane] at u v <;>
    simp only [view,Side.X,Side.Y,Side.base,u,v] <;> ring

#print axioms Chart.ray
#print axioms along_axis

end TriangleTree.FanSample
