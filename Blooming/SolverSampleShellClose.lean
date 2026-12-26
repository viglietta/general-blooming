import SolverSampleShellInner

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

namespace Source
variable (X : Source I r δ)

open Front (dial)
open Clear

structure Sealed : Prop where
  start : Passage X.S X.T X.w (dial r (home I)) X.φ
  first : 0 < X.spine.l
  last : X.spine.u < 1
  rows : ∀ i, (X.file.rows i).u < 1
  cols : ∀ j, 0 < (X.file.cols j).l

variable (g : X.Sealed)
include g

theorem rows_apart (i j : A I) (ne : i ≠ j) :
    Disjoint (X.model.row i).sheet (X.model.row j).sheet := by
  apply Set.disjoint_left.mpr
  intro p h k
  obtain ⟨x,u,e⟩ := X.row_sheet i h
  obtain ⟨y,v,f⟩ := X.row_sheet j k
  have m := congrArg SaddleKin.point (X.swing.injective (e.trans f.symm))
  rcases lt_or_gt_of_ne (show (orderL I i).val ≠ (orderL I j).val from
      fun t => ne ((orderL I).injective (Fin.ext t))) with a|a
  · exact g.start.stage.trimRows X.w j i a (g.rows i) v u m.symm
  exact g.start.stage.trimRows X.w i j a (g.rows j) u v m

theorem cols_apart (i j : B I) (ne : i ≠ j) :
    Disjoint (X.model.col i).sheet (X.model.col j).sheet := by
  apply Set.disjoint_left.mpr
  intro p h k
  obtain ⟨x,u,e⟩ := X.col_sheet i h
  obtain ⟨y,v,f⟩ := X.col_sheet j k
  have m := congrArg SaddleKin.point (e.trans f.symm)
  rcases lt_or_gt_of_ne (show (orderR I i).val ≠ (orderR I j).val from
      fun t => ne ((orderR I).injective (Fin.ext t))) with a|a
  · exact g.start.stage.trimCols X.w j i a (g.cols i) v u m.symm
  exact g.start.stage.trimCols X.w i j a (g.cols j) u v m

theorem cross_apart (i : A I) (j : B I) :
    Disjoint (X.model.row i).sheet (X.model.col j).sheet := by
  apply Set.disjoint_left.mpr
  intro p h k
  obtain ⟨x,u,e⟩ := X.row_sheet i h
  obtain ⟨y,v,f⟩ := X.col_sheet j k
  exact g.start.separate i j x y
    (rowOld X.S X.T X.w (s:=X.file.rows i) i u)
    (colOld X.S X.T X.w (s:=X.file.cols j) j v)
    (congrArg SaddleKin.point (e.trans f.symm))

#print axioms rows_apart
#print axioms cols_apart
#print axioms cross_apart
end Source
end TriangleTree.Book.Jacket.Grid
