import SolverSampleShellVisit
import SolverSampleShellDuel

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample Layout Spread
set_option maxHeartbeats 340000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512

variable {k : ℕ} {I : SingleCut.Instance k} {μ : ℝ}

open Growth Growth.Cover Output Set
open TriangleTree.Blade.Joint (Corner)
open FanSample.Deck (vertices)
set_option synthInstance.maxHeartbeats 100000

namespace Bay
open Station
variable (C : Casing I μ)

theorem west (x : Option (BorderL I)) (i : Option (A I)) :
    compatible C.L.K μ ((support .left (orderL I)).atSide i) i.isSome
      (station C (.left x)).tag := by
  rcases x with _|x
  · exact trivial
  have z := (Border.left_iff (orderL I) (Border.left x)).mpr ⟨x,rfl⟩
  cases i with
  | none => exact left_spine (orderL I) C.L z
  | some i => exact left_bar (orderL I) C.L z i

theorem east (x : Option (BorderR I)) (j : Option (B I)) :
    compatible C.R.K μ ((support .right (orderR I)).atSide j) false
      (station C (.right x)).tag := by
  rcases x with _|x
  · exact trivial
  have z := (Border.right_iff (orderR I) (Border.right x)).mpr (.inr ⟨x,rfl⟩)
  exact ⟨(z _).symm,fun _ => rfl⟩

theorem row_bar (i : A I) (x : Option (RailEnd (rowTurns i))) :
    compatible (C.rows i).K μ 0 true (station C (.row i x)).tag := by
  rcases x with _|x
  · exact trivial
  exact ⟨hook_ne x,fun _ => rfl⟩

theorem col_bar (j : B I) (x : Option (RailEnd (colTurns j))) :
    compatible (C.cols j).K μ 0 false (station C (.col j x)).tag := by
  rcases x with _|x
  · exact trivial
  exact ⟨hook_ne x,fun _ => rfl⟩

end Bay

namespace Template
open Station
variable (M : Template I) (f : M.Fits μ)

def port (i : Bay I) := Bay.station (M.wrap f) i

theorem nearL (x : Option (BorderL I)) : CloseTo (M.port f (.left x)) M.L :=
  nearby (x:=f.L) (h:=left_bound (orderL I) (orderR I) _ _ _ f.L f.R f.seam f.rows)

theorem nearR (x : Option (BorderR I)) : CloseTo (M.port f (.right x)) M.R :=
  nearby (x:=f.R) (h:=right_bound (orderR I) _ f.seam f.cols)

theorem nearRow (i : A I) (x : Option (RailEnd (rowTurns i))) :
    CloseTo (M.port f (.row i x)) (M.row i) :=
  nearby (x:=f.row i)
    (h:=fan_bound _ _ ((support .left (orderL I)).atSide (some i)) true f.L (f.row i) (f.rows i))

theorem nearCol (j : B I) (x : Option (RailEnd (colTurns j))) :
    CloseTo (M.port f (.col j x)) (M.col j) :=
  nearby (x:=f.col j)
    (h:=fan_bound _ _ ((support .right (orderR I)).atSide (some j)) false f.R (f.col j) (f.cols j))

#print axioms nearRow
#print axioms Bay.west
end Template
end TriangleTree.Book.Jacket
