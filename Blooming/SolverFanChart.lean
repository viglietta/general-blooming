import SolverFanBasis
import SolverSampleView

noncomputable section
namespace TriangleTree.FanSample
open SaddleKin

theorem normal_in_signed (d : Side) (a t A : ℝ) :
    Blade.signed (rightSide d) (normal d a t A) = ⟨1,-alpha a t A,-a⟩ := by
  cases d <;> rfl

namespace Chart
variable {m : ℕ} (C : Chart m)

theorem direction : ∃ k : ℝ, 0 < k ∧
    Blade.signed (rightSide C.side) C.chain.pose.frame.b =
      sm k ⟨1,-alpha C.tilt C.rise C.rate,-C.tilt⟩ := by
  obtain ⟨d,p,h⟩ := C.chain.pose.orientation
  refine ⟨_,mul_pos p (C.root 0),?_⟩
  rw [h,C.chart_normal,smul_smul,Blade.signed_smul,normal_in_signed]

theorem axes {r u J H : ℝ}
    (p : Blade.Projected C.chain.pose (rightSide C.side) r u 10 J H)
    (k : C.rise = r^10) (t : |C.rate| ≤ 2*r^39)
    (a : |C.tilt| ≤ 2*r^19) (h : |C.tilt| ≤ H*r^20) :
    C.chain.pose.axes (rightSide C.side) r H := by
  obtain ⟨d,l,g⟩ := C.direction
  rw [k] at g
  exact p.axes (Blade.Normal.of_direction p.pos.le p.small
    ((by norm_num : (0:ℝ) ≤ 32).trans p.large) a h t l
    ((Blade.signed_sq _ _).trans C.chain.pose.frame.unit_b) g)

#print axioms axes
end Chart
end TriangleTree.FanSample
