import SolverBookHingeTube
import SolverBookHingeIssued
import SolverSampleShellRays

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample Layout Spread
set_option maxHeartbeats 200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512

variable {k : ℕ} {I : SingleCut.Instance k} {μ : ℝ}
open HingeTurn

open Growth Growth.Cover Output Set
open TriangleTree.Blade.Joint (Corner)
open Joint (endVal)
set_option synthInstance.maxHeartbeats 100000

namespace Station
variable {n : ℕ} {P : Point} {z : ℝ} {b : Option (Fin (n+1))}
    {m : Slot (Fin (n+1))} {A : Mounted n} {s : Fin (n+1) → ℝ}
    {x : A.shape.Fits μ} {h : Polygon.Bounded μ s}

theorem advance (E : Placement) (d : ℝ) (F : Placement) (u : d ≤ 79)
    (w : Budgeted μ d E F)
    (r : (Station.mk _ (A.add x s h) b m).Released z P) :
    Mounted.Near (A.swap F) (E.f P) μ := by
  obtain ⟨X,g,rfl⟩ := r.issued
  obtain ⟨Y,y,l⟩ := Mounted.swing_tube (A:=A.swap F) (s:=s) (h:=h) (x:=x) (B:=b) (m:=m)
    (P:=X) g (show (1:ℝ) ∈ Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩)
  rw [sub_self] at l
  have v := SaddleShell.radius_pos x.small.1
  let Q := trace (A.add x s h).K (thickness μ) X m 0
  have t : dist (F.f Q) Y ≤ 11*SaddleShell.radius μ := l
  exact ⟨Y,y,le_trans (dist_triangle (E.f Q) (F.f Q) Y)
    (by linarith only [w Q,t,mul_le_mul_of_nonneg_right u v.le])⟩

end Station

namespace Template.Track
variable {M : Template I} {f : M.Fits μ} {D : Track I} {z : ℝ} {P : Point}
    (a : M.Bonded f D)

include a in
theorem shift_bound (u : z ∈ UnitRange) :
    Budgeted μ (0+20) (D.west M f z) D.L :=
  Budgeted.step unshifted a.spine u

include a in
theorem nearL {i : Option (BorderL I)} (h : (M.port f (.left i)).Released z P) :
    Mounted.Near (M.L.swap D.L) ((D.west M f z).f P) μ :=
  Station.advance (A:=M.L) (x:=f.L)
    (h:=left_bound (orderL I) (orderR I) _ _ _ f.L f.R f.seam f.rows)
    (b:=none) (m:=(M.port f (.left i)).tag)
    _ _ _ (by norm_num : (0:ℝ)+20 ≤ 79) (shift_bound a h.layer) h

theorem nearR {j : Option (BorderR I)} (h : (M.port f (.right j)).Released z P) :
    Mounted.Near M.R (M.R.E.f P) μ :=
  Station.advance (A:=M.R) (x:=f.R)
    (h:=right_bound (orderR I) _ f.seam f.cols)
    (b:=some (link _)) (m:=(M.port f (.right j)).tag)
    _ _ M.R.E (by norm_num : (0:ℝ) ≤ 79) unshifted h

include a in
theorem nearRow {i : A I} {u : Option (RailEnd (rowTurns i))}
    (h : (M.port f (.row i u)).Released z P) :
    Mounted.Near ((M.row i).swap (D.U i)) ((D.row M f z i).f P) μ :=
  Station.advance (A:=M.row i) (x:=f.row i)
    (h:=fan_bound _ _ ((support .left (orderL I)).atSide (some i)) true f.L (f.row i) (f.rows i))
    (b:=none) (m:=(M.port f (.row i u)).tag)
    _ _ _ (by norm_num : (0:ℝ)+20+20 ≤ 79)
    (Budgeted.step (shift_bound a h.layer) (a.west i) h.layer) h

include a in
theorem nearCol {j : B I} {u : Option (RailEnd (colTurns j))}
    (h : (M.port f (.col j u)).Released z P) :
    Mounted.Near ((M.col j).swap (D.V j)) ((D.col M f z j).f P) μ :=
  Station.advance (A:=M.col j) (x:=f.col j)
    (h:=fan_bound _ _ ((support .right (orderR I)).atSide (some j)) false f.R (f.col j) (f.cols j))
    (b:=none) (m:=(M.port f (.col j u)).tag)
    _ _ _ (by norm_num : (0:ℝ)+20 ≤ 79)
    (Budgeted.step unshifted (a.east j) h.layer) h

#print axioms nearRow
#print axioms nearCol
end Template.Track
end TriangleTree.Book.Jacket
