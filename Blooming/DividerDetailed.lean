import DividerSigned
import DividerMotionIncidenceDegree
import DividerPhaseCornerEdges
import DividerPhaseCornerMotion

noncomputable section
namespace FreeNet.Distributed.Twelve
open SaddleShell SaddleShell.DividerMotion SaddleShell.ActualFaces
open scoped Classical
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n}

namespace Model
open DividerTree.Slabs
variable (B : Model I)
structure Shape : Prop where
  closed : B.X.ClosedGeometry
  incidence : ∀ d e, d ≠ e → CommonFace (B.X.polygon d) (B.X.polygon e)
  vertex : ∀ P, (∃ d, IsCorner (B.X.polygon d) P) →
    ({d | P ∈ B.X.polygon d}.ncard = 3 ∨ {d | P ∈ B.X.polygon d}.ncard = 4) ∧
    ∀ e, P ∈ B.X.polygon e → IsCorner (B.X.polygon e) P
  edge : ∀ d e, B.X.layout.Adj d e →
    ∃ x y, x ≠ y ∧ B.X.patch d ∩ B.X.patch e = Actual.edge2 x y ∧
      Convex ℝ (B.X.patch d \ {x}) ∧ Convex ℝ (B.X.patch e \ {x}) ∧
      Convex ℝ (B.X.patch d \ {y}) ∧ Convex ℝ (B.X.patch e \ {y})
  corner : ∀ d e, d ≠ e → ¬ B.X.layout.Adj d e →
    Disjoint (B.X.patch d) (B.X.patch e) ∨
      ∃ w, B.X.patch d ∩ B.X.patch e = {w} ∧
        Convex ℝ (B.X.patch d \ {w}) ∧ Convex ℝ (B.X.patch e \ {w}) ∧
        ∃ P ∈ vertices (B.X.polygon d) ∩ vertices (B.X.polygon e),
          B.X.draw d P = w ∧ B.X.draw e P = w ∧ B.X.labels.linked P d e
  separated : ∀ d e, d ≠ e → Disjoint (interior (B.X.patch d)) (B.X.patch e)

theorem shape : B.Shape where
  closed := B.geometry
  incidence _ _ := B.X.incidence B.g.physical (B.g.safe B.folded)
  vertex _ hp := ⟨B.X.vertex_degree B.g.physical (B.g.matched B.A.complete) (B.g.safe B.folded) hp,
    B.X.incident_corner B.g.physical (B.g.safe B.folded) hp⟩
  edge _ _ := B.X.strict_edge B.g.physical (B.g.safe B.folded) (B.g.safe B.flat)
  corner _ _ := B.X.strict_corners B.g.physical (B.g.safe B.folded) (B.g.safe B.flat)
  separated _ _ := B.X.draw_disjoint B.g.physical (B.g.safe B.folded) B.geometry.strict

#print axioms shape
end Model
end FreeNet.Distributed.Twelve
