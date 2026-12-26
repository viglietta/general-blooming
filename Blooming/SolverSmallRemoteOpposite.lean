import SolverSampleShellOpaque
import SolverBookPrecision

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

open Clear Set

variable (g : X.Sealed)
include g

theorem row_against (i : A I) {θ t : ℝ} (s : 0 < θ) (eθ : θ ≤ Real.pi)
    (d : Narrow θ ∨ t = stopL X.S i) {P : V} (c : (X.rowsAt i).contains P)
    {p : Point} (b : p ∈ convexHull ℝ (range X.east)) :
    (opened X.base.back θ).f (coords (leftAt X.S i t P)) ≠ p := by
  intro e
  have k := hinge_line X.S X.T
  have l := right_set X.S X.T (show rightPins X.S X.T ⊆ rightPins X.S X.T from Set.Subset.rfl)
  have u := rowOld X.S X.T X.w (s:=X.file.rows i) i c
  have d' : Narrow θ ∨ Front.depth r (leftAt X.S i t P) = 0 :=
    d.imp_right (fun u' => by rw [u']; exact row_plane X.S X.T X.w i u)
  let Q := SaddleKin.point p
  obtain ⟨_,z,_⟩ := row_touch k s eθ
    (row_cone X.S X.T X.w i u t) l (q:=Q)
    (convexHull_min X.old_east (convex_convexHull ℝ _) b) d' (congrArg SaddleKin.point e)
  have m : coords Q ∈ convexHull ℝ (range X.east) := b
  rw [z] at m
  have w := Bevel.mask (fun x hx => right_axis k l (q:=SaddleKin.point x) hx) X.old_east
  have o := (Bevel.lift X.spine X.cut_east w m).2.2 (by simp [projected,SaddleKin.cross,SaddleKin.sub])
  have y := Bevel.openX X.spine k g.first g.last (convexHull_mono Set.inter_subset_right o)
  exact lt_irrefl _ y.2

theorem against_col (i : B I) {θ t : ℝ} (s : 0 < θ) (eθ : θ ≤ Real.pi)
    (d : Narrow θ ∨ t = stopR X.T i) {Q : V} (c : (X.colsAt i).contains Q)
    {q : Point} (n : q ∈ convexHull ℝ (range X.west)) :
    (opened X.base.back θ).f q ≠ coords (rightAt X.T i t Q) := by
  intro e
  have k := hinge_line X.S X.T
  have l := left_set X.S X.T (show leftPins X.S X.T ⊆ leftPins X.S X.T from Set.Subset.rfl)
  have u := colOld X.S X.T X.w (s:=X.file.cols i) i c
  have d' : Narrow θ ∨ Front.depth r (rightAt X.T i t Q) = 0 :=
    d.imp_right (fun u' => by rw [u']; exact col_plane X.S X.T X.w i u)
  let P := SaddleKin.point q
  obtain ⟨z,_,_⟩ := col_touch k s eθ
    (col_cone X.S X.T X.w i u t) l (p:=P)
    (convexHull_min X.old_west (convex_convexHull ℝ _) n) d' (congrArg SaddleKin.point e)
  have m : coords P ∈ convexHull ℝ (range X.west) := n
  rw [z] at m
  have w := Bevel.mask (fun x hx => left_axis k l (p:=SaddleKin.point x) hx) X.old_west
  have o := (Bevel.lift X.spine X.cut_west w m).2.2
    (by simp [projected,SaddleKin.cross,SaddleKin.sub,mul_comm])
  have y := Bevel.openX X.spine k g.first g.last (convexHull_mono Set.inter_subset_right o)
  exact lt_irrefl _ y.1

#print axioms row_against
#print axioms against_col
end Source
end TriangleTree.Book.Jacket.Grid
