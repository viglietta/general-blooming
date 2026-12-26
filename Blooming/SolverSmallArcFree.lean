import SolverSmallArcWindows
import SolverSmallArcSideRoom

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

namespace SweepTest
open SaddleShell (Point)
variable {J ι : Type}

open Complexity FreeNet.Distributed.Twelve.ShellScale.Code
open SaddleKin (V)
open Book.Attach.Backbone (direction)
variable {X : Type} {s : X → Word}
set_option synthInstance.maxSize 512

open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FiniteDrawing.Compile.Serial (Computes)
open Serial (Layout Listed labels)

open SaddleShell (Placement)
open Book.Jacket (FrameData)

open SaddleKin (Side)
open TriangleTree.Blade.Joint (Corner)
open FanSample
open Book.Clear.Windows (Limits Phase)

open SaddleKin (point)
open Comparisons Comparisons.Wing
open Book.Attach (footL footR)
open Book.Clear (leftAt rightAt stopL stopR rowRate colRate opened)
open Book.Output (RowFan ColFan)
open Book.Jacket.Grid (Source)
open Set
set_option maxRecDepth 4096
set_option maxHeartbeats 340000

variable {n : ℕ} {I : SingleCut.Instance n} {r δ : ℝ}
variable (M : Source I r δ)

variable {F : Stroke Corner → Prop} {w θ μ : ℝ} {v : Blade I → ℝ}
open Book.Clear (Stage finish Fine Narrow)

open Book.Jacket (Mounted)
variable {M} (g : M.Sealed) (b : Blades M F) (a : Boards M F) (d : GapOn F w)
  (stage : Stage M.S M.T v) (fine : Fine r M.φ)
  (l : M.φ ≤ θ) (u : θ ≤ Real.pi) (ord : θ = M.φ ∨ v = finish M.S M.T)
  (cost : 400*SaddleShell.radius μ ≤ w)

include g b a d fine cost

theorem free_of_gap (lo : r^2 ≤ δ)
    (margin : 200*SaddleShell.radius μ ≤ min (r^47/2) w) :
    M.Free μ := by
  intro v θ t l u ord
  refine ⟨row_wide g b d t cost θ,col_wide g b d t cost,?_,?_,?_⟩
  · intro i p hp q hq
    obtain ⟨P,c,rfl⟩ := M.row_move v θ i hp
    rw [M.east_sheet] at hq
    exact (margin.trans (min_le_right _ _)).trans
      (west_margin g b a d t fine l u ord i c hq)
  · intro j p hp q hq
    obtain ⟨r,e,rfl⟩ := M.west_move θ hp
    obtain ⟨Q,c,rfl⟩ := M.col_move v j hq
    exact (margin.trans (min_le_right _ _)).trans
      (east_margin g b a d t fine l u ord j e c)
  intro i j p hp q hq
  obtain ⟨P,c,rfl⟩ := M.row_move v θ i hp
  obtain ⟨Q,e,rfl⟩ := M.col_move v j hq
  exact margin.trans (cross_margin b d t fine l u ord lo i j c e)

omit cost in
theorem paid (lo : r^2 ≤ δ) (pos : 0 < μ)
    (h : μ ≤ min 1 (min (r^47/2) w / 400)) : M.Free μ := by
  have t := (le_min_iff.mp h).1
  have y := (le_min_iff.mp h).2
  have l : SaddleShell.radius μ ≤ μ := by
    unfold SaddleShell.radius
    rw [div_le_iff₀ (by positivity),← pow_succ']
    exact pow_le_pow_of_le_one pos.le t (by decide)
  have z : 0 < SaddleShell.radius μ := SaddleShell.radius_pos pos
  apply free_of_gap g b a d fine _ lo
  · linarith only [y,l,z]
  linarith only [y,l,min_le_right (r^47/2) w]

#print axioms free_of_gap
#print axioms paid

end SweepTest
end TriangleTree.SmallTest
