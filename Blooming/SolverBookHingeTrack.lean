import SolverBookHingeArms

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

namespace Template

structure Track (I : SingleCut.Instance k) where
  L : Placement
  U : A I → Placement
  V : B I → Placement

variable (M : Template I) (f : M.Fits μ)

def first : Track I where
  L := M.L.E
  U i := (M.row i).E
  V j := (M.col j).E

structure Bonded (D : Track I) : Prop where
  spine : aligned (M.wrap f).R (M.wrap f).L (M.wrap f).right.base
    (M.wrap f).left.base true M.R.E D.L
  west : ∀ i, aligned (M.wrap f).L ((M.wrap f).rows i) ((M.wrap f).left.atEdge i) 0 false D.L (D.U i)
  east : ∀ j, aligned (M.wrap f).R ((M.wrap f).cols j) ((M.wrap f).right.atEdge j) 0 true M.R.E (D.V j)

theorem first_bonded : M.Bonded f M.first :=
  ⟨(M.spineArm f).old,fun i => (M.rowArm f i).old,fun j => (M.colArm f j).old⟩

namespace Track
variable (D : Track I) (p : ℝ)

def west :=
  rear (M.wrap f).R (M.wrap f).L (M.wrap f).right.base
    (M.wrap f).left.base true M.R.E D.L p

def row (i : A I) :=
  rear (M.wrap f).L ((M.wrap f).rows i) ((M.wrap f).left.atEdge i) 0 false (D.west M f p) (D.U i) p

def col (j : B I) :=
  rear (M.wrap f).R ((M.wrap f).cols j) ((M.wrap f).right.atEdge j) 0 true M.R.E (D.V j) p

theorem bias_west : biased (D.west M f p) D.L := parallel_rear

theorem west_rest : M.first.west M f p = M.L.E := (M.spineArm f).rest p

theorem row_rest (i : A I) : M.first.row M f p i = (M.row i).E := by
  rw [row,west_rest]
  exact (M.rowArm f i).rest p

theorem col_rest (j : B I) : M.first.col M f p j = (M.col j).E :=
  (M.colArm f j).rest p

open Blade.Joint (ContinuousAtPoints)
variable {X : Type} [TopologicalSpace X]

structure Smooth (R : X → Track I) : Prop where
  left : ContinuousAtPoints (fun x => (R x).L)
  rows : ∀ i, ContinuousAtPoints (fun x => (R x).U i)
  cols : ∀ j, ContinuousAtPoints (fun x => (R x).V j)

variable {R : X → Track I}

theorem stand (E : Placement) : ContinuousAtPoints (fun _ : X => E) :=
  fun _ => continuous_const

theorem swing {E G : X → Placement} {P Q : Point}
    (a : ContinuousAtPoints E) (b : ContinuousAtPoints G) :
    ContinuousAtPoints (fun x => shuttle (E x) (G x) P Q) :=
  fun Y => (a P).add ((b Y).sub (b Q))

theorem Smooth.west (h : Smooth R) :
    ContinuousAtPoints (fun x => (R x).west M f p) :=
  swing (stand _) h.left

theorem Smooth.row (h : Smooth R) (i : A I) :
    ContinuousAtPoints (fun x => (R x).row M f p i) :=
  swing (h.west M f p) (h.rows i)

theorem Smooth.col (h : Smooth R) (j : B I) :
    ContinuousAtPoints (fun x => (R x).col M f p j) :=
  swing (stand _) (h.cols j)

#print axioms row_rest
#print axioms Smooth.row
end Track
end Template
end TriangleTree.Book.Jacket
