import SolverSampleShellRays
import SolverSampleShellBoth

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

namespace Template
open Station

variable (M : Template I) (f : M.Fits μ) (d : M.Room μ)

include d in
theorem pairing (x y : Bay I) (p : Live (M.port f x)) (q : Live (M.port f y))
    (ne : x ≠ y) : Gauge.Law (M.port f x) (M.port f y) := by
  rcases x with x|x|⟨i,x⟩|⟨i,x⟩ <;> rcases y with y|y|⟨j,y⟩|⟨j,y⟩
  · exact Gauge.choices (M.wrap f).L none Border.left Bay.left_injective
      (fun z => kind (orderL I) (Border.left z)) (x:=x) (y:=y) p q
      (fun e => ne (congrArg Dock.left e))
  · exact Gauge.linked p q (M.seam_linked f).joint
      (Bay.west (M.wrap f) x none) (Bay.east (M.wrap f) y none)
  · exact Gauge.linked p q (M.row_linked f j).joint
      (Bay.west (M.wrap f) x (some j)) (Bay.row_bar (M.wrap f) j y)
  · exact Gauge.wide (M.nearL f x) (M.nearCol f j y) (d.east j)
  · exact (Gauge.linked q p (M.seam_linked f).joint
      (Bay.west (M.wrap f) y none) (Bay.east (M.wrap f) x none)).symm
  · exact Gauge.choices (M.wrap f).R (some (link _)) Border.right Bay.right_injective
      (fun _ => false) (x:=x) (y:=y) p q (fun e => ne (congrArg Dock.right e))
  · exact (Gauge.wide (M.nearRow f j y) (M.nearR f x) (d.west j)).symm
  · exact Gauge.linked p q (M.col_linked f j).joint
      (Bay.east (M.wrap f) x (some j)) (Bay.col_bar (M.wrap f) j y)
  · exact (Gauge.linked q p (M.row_linked f i).joint
      (Bay.west (M.wrap f) y (some i)) (Bay.row_bar (M.wrap f) i x)).symm
  · exact Gauge.wide (M.nearRow f i x) (M.nearR f y) (d.west i)
  · by_cases h : i = j
    · subst j
      exact Gauge.choices ((M.wrap f).rows i) none Bay.hook Bay.hook_injective
        (fun _ => true) (x:=x) (y:=y) p q (fun e => ne (congrArg (Dock.row i) e))
    exact Gauge.wide (M.nearRow f i x) (M.nearRow f j y) (d.rows i j h)
  · exact Gauge.wide (M.nearRow f i x) (M.nearCol f j y) (d.cross i j)
  · exact (Gauge.wide (M.nearL f y) (M.nearCol f i x) (d.east i)).symm
  · exact (Gauge.linked q p (M.col_linked f i).joint
      (Bay.east (M.wrap f) y (some i)) (Bay.col_bar (M.wrap f) i x)).symm
  · exact (Gauge.wide (M.nearRow f j y) (M.nearCol f i x) (d.cross j i)).symm
  by_cases h : i = j
  · subst j
    exact Gauge.choices ((M.wrap f).cols i) none Bay.hook Bay.hook_injective
      (fun _ => false) (x:=x) (y:=y) p q (fun e => ne (congrArg (Dock.col i) e))
  exact Gauge.wide (M.nearCol f i x) (M.nearCol f j y) (d.cols i j h)

#print axioms pairing
end Template
end TriangleTree.Book.Jacket
