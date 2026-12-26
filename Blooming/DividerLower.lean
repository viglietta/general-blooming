import DividerFilmExit
import DividerSpineFilm
import DividerPhaseInside
import DividerTrial
import DividerMotionClosed

noncomputable section
namespace FreeNet.Distributed.Twelve.Scheme.Joints
open SaddleShell SaddleShell.DividerMotion SaddleShell.ActualFaces Hinge
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r D μ η δ σ : ℝ}
    {Z : Scheme I} {S : Scale I r D} {U : Type} [TopologicalSpace U] {u v : U}
    (A : Z.Joints S) (g : A.build.Good μ η δ)
    (X : DividerTree.Slabs.Actual Z.D.mount g.tree)

theorem necessary [PreconnectedSpace U] (hD : RoomFor I D)
    (start : A.At 0 σ (Front.dial r (Twelve.home I))) (small : Hinge.small r σ)
    (M : X.data.Attempt u v) (ok : M.clear) : I.canReverse := by
  let F := A.readFilm g X M.move M.cont M.rigid M.start M.finish M.keeps
  apply F.no_fold start hD small
  intro t i j ne x hx y hy
  apply ok t (X.layout.base false (.inr i)) (X.layout.base false (.inr j)) _
    (site A (.inr i) x) _ (site A (.inr j) y)
  all_goals first
    | exact fun e => ne (Sum.inr.inj (Prod.mk.inj (Sum.inl.inj e)).2)
    | simp only [DividerTree.Slabs.Actual.data,A.base_eq g X]
      first | exact site_inside A i hx | exact site_inside A j hy

#print axioms necessary
end FreeNet.Distributed.Twelve.Scheme.Joints
