import AxisChosen
import AxisDevelop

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

open TriangleTree.Deform


open Blade.Joint (Corner)
open Development



variable {μ : ℝ} (fit : (ref I).model.Fits μ)

theorem impossible {Q : Points I} {d : ℝ}
    (a : ((ref I).model.wrap fit).Closed)
    (hd : 0 < d) (g : Gap (Repaired.complex I) ((ref I).model.wrap fit).position d)
    (near : ∀ i, dist (locatedAt I Q i) (((ref I).model.wrap fit).position i) ≤
      min ((Crossing.Canonical.parameter I)^100/2) (d/4))
    (general : General (locatedAt I Q))
    (stay : ∃ Y W : ℝ, 0 < Y ∧ 0 < W ∧ Preserved I Q Y W)
    (m : Reader.Rows (disk I) (locatedAt I Q ∘ Casing.sew I) (triangles I (locatedAt I Q)))
    (rule : SaddleShell.ContactPolicy)
    (motion : FiniteDrawing.Motion (Output.data (triangles I (locatedAt I Q))
      (Address.terminal m.linkage (triangles I (locatedAt I Q)))) rule) : I.canReverse := by
  obtain ⟨Y,W,y,w,fixed⟩ := stay
  obtain ⟨H,h⟩ := from_actual I fit a Q
  obtain ⟨P,l,u,lt,L,R⟩ := anchors_read I h y w fixed
  have v := Clear.scaled_parameter (binding I (Crossing.Canonical.left I) (Crossing.Canonical.right I))
  have ball := nominal_ball I ((ref I).model.wrap fit) a
  exact reverse_development I (Crossing.Canonical.left I) (Crossing.Canonical.right I) (Crossing.Canonical.board I) v.1 v.2 hd g ball near general
    H P lt L R m rule motion

#print axioms impossible
end TriangleTree.Book.Jacket.Repaired
end
