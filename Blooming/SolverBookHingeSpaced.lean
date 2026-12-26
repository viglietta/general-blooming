import SolverBookHingeTrack
import SolverSampleShellBall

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

namespace Mounted
variable {n m : ℕ} {P : Point} {A : Mounted n} {C : Mounted m}

def Wide (A : Mounted n) (C : Mounted m) (μ : ℝ) :=
  ∀ P ∈ A.sheet, ∀ Q ∈ C.sheet, 200*SaddleShell.radius μ ≤ dist P Q

def Near (A : Mounted n) (P : Point) (μ : ℝ) :=
  ∃ U ∈ A.sheet, dist P U ≤ 90*SaddleShell.radius μ

theorem Wide.separate (g : Wide A C μ) (h : 0 < μ) (p : Near A P μ) (q : Near C P μ) :
    False := by
  obtain ⟨X,a,l⟩ := p
  obtain ⟨Y,b,r⟩ := q
  rw [dist_comm P X] at l
  linarith only [g X a Y b,l,r,dist_triangle X P Y,SaddleShell.radius_pos h]

theorem Wide.gap (g : Wide A C μ) (h : 0 < μ) : Gap A C μ := by
  intro X a Y b
  linarith only [g X a Y b,SaddleShell.radius_pos h]

end Mounted

namespace Template.Track
variable (D : Track I) (M : Template I)

structure Spaced (μ : ℝ) : Prop where
  rows : ∀ i j, i ≠ j → Mounted.Wide ((M.row i).swap (D.U i)) ((M.row j).swap (D.U j)) μ
  cols : ∀ i j, i ≠ j → Mounted.Wide ((M.col i).swap (D.V i)) ((M.col j).swap (D.V j)) μ
  west : ∀ i, Mounted.Wide ((M.row i).swap (D.U i)) M.R μ
  east : ∀ j, Mounted.Wide (M.L.swap D.L) ((M.col j).swap (D.V j)) μ
  cross : ∀ i j, Mounted.Wide ((M.row i).swap (D.U i)) ((M.col j).swap (D.V j)) μ

theorem room (h : M.first.Spaced M μ) (v : 0 < μ) : M.Room μ :=
  ⟨fun i j n => (h.rows i j n).gap v,fun i j n => (h.cols i j n).gap v,
    fun i => (h.west i).gap v,fun j => (h.east j).gap v,fun i j => (h.cross i j).gap v⟩

#print axioms room
end Template.Track
end TriangleTree.Book.Jacket
