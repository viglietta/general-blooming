import SolverSampleShellClose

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
open Clear Set

theorem old_west : range X.west ⊆ convexHull ℝ (leftPins X.S X.T) := by
  rintro _ ⟨i,rfl⟩
  exact X.h.rows.geometry.contained i.val i.isLt

theorem old_east : range X.east ⊆ convexHull ℝ (rightPins X.S X.T) := by
  rintro _ ⟨i,rfl⟩
  exact X.h.cols.geometry.contained i.val i.isLt

theorem cut_west :
    Bevel.cut X.spine (range X.west) (footL I X.S) (footR I X.T) :=
  Order.covered .left _ X.west_order (Order.lineMarks X.h.rows.page.spine) Set.Subset.rfl

theorem cut_east :
    Bevel.cut X.spine (range X.east) (footL I X.S) (footR I X.T) :=
  Order.covered .right _ X.east_order (Order.lineMarks X.h.cols.page.spine) Set.Subset.rfl

variable (g : X.Sealed)
include g

theorem row_east (i : A I) : Disjoint (X.model.row i).sheet X.model.R.sheet := by
  apply Set.disjoint_left.mpr
  intro p a b
  obtain ⟨P,c,e⟩ := X.row_sheet i a
  rw [X.east_sheet] at b
  have k := hinge_line X.S X.T
  have l := right_set X.S X.T (show rightPins X.S X.T ⊆ rightPins X.S X.T from Set.Subset.rfl)
  have u := rowOld X.S X.T X.w (s:=X.file.rows i) i c
  have d : Narrow X.φ ∨ Front.depth r (leftAt X.S i (dial r (home I) (.inl i)) P) = 0 := by
    rcases g.start.phase with s|s
    · exact .inl s
    rw [s]
    exact .inr (row_plane X.S X.T X.w i u)
  let Q := SaddleKin.point p
  obtain ⟨_,z,_⟩ := row_touch k g.start.start g.start.stop
    (row_cone X.S X.T X.w i u (dial r (home I) (.inl i))) l (q:=Q)
    (convexHull_min X.old_east (convex_convexHull ℝ _) b) d (congrArg SaddleKin.point e)
  have m : coords Q ∈ convexHull ℝ (range X.east) := b
  rw [z] at m
  have w := Bevel.mask (fun x hx => right_axis k l (q:=SaddleKin.point x) hx) X.old_east
  have o := (Bevel.lift X.spine X.cut_east w m).2.2 (by simp [projected,SaddleKin.cross,SaddleKin.sub])
  have y := Bevel.openX X.spine k g.first g.last (convexHull_mono Set.inter_subset_right o)
  exact lt_irrefl _ y.2

theorem west_col (i : B I) : Disjoint X.model.L.sheet (X.model.col i).sheet := by
  apply Set.disjoint_left.mpr
  intro p a b
  obtain ⟨Q,c,e⟩ := X.col_sheet i b
  rw [X.west_sheet] at a
  obtain ⟨q,n,f⟩ := a
  have k := hinge_line X.S X.T
  have l := left_set X.S X.T (show leftPins X.S X.T ⊆ leftPins X.S X.T from Set.Subset.rfl)
  have u := colOld X.S X.T X.w (s:=X.file.cols i) i c
  have d : Narrow X.φ ∨ Front.depth r (rightAt X.T i (dial r (home I) (.inr i)) Q) = 0 := by
    rcases g.start.phase with s|s
    · exact .inl s
    rw [s]
    exact .inr (col_plane X.S X.T X.w i u)
  let P := SaddleKin.point q
  obtain ⟨z,_,_⟩ := col_touch k g.start.start g.start.stop
    (col_cone X.S X.T X.w i u (dial r (home I) (.inr i))) l (p:=P)
    (convexHull_min X.old_west (convex_convexHull ℝ _) n) d (congrArg SaddleKin.point (f.trans e.symm))
  have m : coords P ∈ convexHull ℝ (range X.west) := n
  rw [z] at m
  have w := Bevel.mask (fun x hx => left_axis k l (p:=SaddleKin.point x) hx) X.old_west
  have o := (Bevel.lift X.spine X.cut_west w m).2.2
    (by simp [projected,SaddleKin.cross,SaddleKin.sub,mul_comm])
  have y := Bevel.openX X.spine k g.first g.last (convexHull_mono Set.inter_subset_right o)
  exact lt_irrefl _ y.1

theorem clear : X.model.Clear :=
  ⟨X.rows_apart g,X.cols_apart g,X.row_east g,X.west_col g,X.cross_apart g⟩

#print axioms clear
end Source
end TriangleTree.Book.Jacket.Grid
