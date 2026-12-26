import SolverSampleShellSource

noncomputable section
namespace TriangleTree.Book.Jacket.Grid
open SaddleShell
open SaddleKin (V coords)
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FanSample Attach Comparisons Comparisons.Wing
open FanSample.Clip (Interval)
open Clear.Order.Layout (corner upper)
open scoped Classical
set_option maxHeartbeats 255000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512

variable {k : ℕ} {I : SingleCut.Instance k} {r δ : ℝ}

open Layout

theorem next_val {n : ℕ} {E : Type} (d : SaddleKin.Side) (e : E ≃ Fin n) (i) :
    ((support d e).atSide i+1).val = ((support d e).atSide i).val+1 := by
  have x : ((support d e).atSide i).val ≤ 2*n+1 := location _ _ _
  rw [Fin.val_add_one]
  split
  next h => rw [h,Fin.val_last] at x; omega
  rfl

theorem axial {a c : V} {p : Point} {s : ℝ} (h : p = coords (trim a c s)) :
    projected a c (SaddleKin.point p) = 0 := by
  rw [h]
  simp only [projected,SaddleKin.cross,SaddleKin.sub,SaddleKin.point,trim,mix3,coords]
  ring

theorem motionless {a c : V} (h : Attach.Backbone r a c) (t z : ℝ) :
    (Clear.opened h t).f (coords (trim a c z)) = coords (trim a c z) := by
  change (Clear.opened h t).f (mix3 (coords a) (coords c) z) = _
  rw [Placement.affine,Clear.opened_apply,Clear.opened_apply,(Clear.fixed a c t).1,
    (Clear.fixed a c t).2]
  rfl

namespace Source
variable (X : Source I r δ)

abbrev a (I : SingleCut.Instance k) := (support .left (orderL I)).atSide none
abbrev c (I : SingleCut.Instance k) := (support .right (orderR I)).atSide none

theorem w0 : X.west (a I) = coords (rim I X.S X.T X.spine.l) := X.h.rows.own

theorem w1 : X.west (a I+1) = coords (rim I X.S X.T X.spine.u) :=
  (congrArg X.file.left (next_val .left (orderL I) none)).trans X.h.rows.opp

theorem e0 : X.east (c I) = coords (rim I X.S X.T X.spine.u) := X.h.cols.own

theorem e1 : X.east (c I+1) = coords (rim I X.S X.T X.spine.l) :=
  (congrArg X.file.right (next_val .right (orderR I) none)).trans X.h.cols.opp

theorem west_facing : Aligned X.westPoly (a I) false :=
  X.base.facing (by omega) X.west_order
    (fun j => (X.west_in j).level) (fun j => (X.west_in j).side)
    (axial (s:=X.spine.l) X.w0) (axial (s:=X.spine.u) X.w1)

theorem east_facing : Aligned X.eastPoly (c I) false :=
  X.base.facing (by omega) X.east_order
    (fun j => (X.east_in j).level) (fun j => (X.east_in j).side)
    (axial (s:=X.spine.u) X.e0) (axial (s:=X.spine.l) X.e1)

theorem seam :
    X.eastMount.Register X.westMount (c I) (a I) false true X.φ := by
  apply X.base.links X.west_facing X.east_facing X.pos X.acute
  intro f
  cases f
  · change X.eastMount.vertex (c I+1) = X.westMount.vertex (a I)
    rw [X.east_vertex,X.west_vertex,X.e1,X.w0]
    exact (motionless X.base.back X.φ X.spine.l).symm
  change X.eastMount.vertex (c I) = X.westMount.vertex (a I+1)
  rw [X.east_vertex,X.west_vertex,X.e0,X.w1]
  exact (motionless X.base.back X.φ X.spine.u).symm

#print axioms seam
end Source
end TriangleTree.Book.Jacket.Grid
