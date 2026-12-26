import SolverSampleStrip
import SolverTriangularSerialWingOrderSpots

noncomputable section
namespace TriangleTree.FanSample
open SaddleKin Crossing
open scoped Classical
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512

open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge
open FiniteDrawing.Compile.Serial (Computes)
open Comparisons Comparisons.Wing Book.Attach

variable {n : ℕ} {I : SingleCut.Instance n} {d : ℝ}

abbrev rowSize (i : A I) := Fintype.card (rowPlace I i)
abbrev colSize (j : B I) := Fintype.card (colPlace I j)

def rowSite (i : A I) (z : Fin (rowSize i)) := ((rowIndex I i).symm z).val
def colSite (j : B I) (z : Fin (colSize j)) := ((colIndex I j).symm z).val

theorem rowLive (i : A I) (z : Fin (rowSize i)) :
    occupied I (plan I) i (rowSite i z) := ((rowIndex I i).symm z).property
theorem colLive (j : B I) (z : Fin (colSize j)) :
    occupied I (plan I) (colSite j z) j := ((colIndex I j).symm z).property

theorem rowAt (i : A I) (z : rowPlace I i) : rowSite i (rowIndex I i z) = z.val :=
  congrArg Subtype.val ((rowIndex I i).symm_apply_apply z)
theorem colAt (j : B I) (z : colPlace I j) : colSite j (colIndex I j z) = z.val :=
  congrArg Subtype.val ((colIndex I j).symm_apply_apply z)

def rowStrip (d : ℝ) (i : A I) : FanSample.Strip (rowSize i) where
  station z := (orderR I (rowSite i z)).val
  profile z := (Profile.station d i (rowSite i z)).1
  ordered := by
    intro x y h
    apply (rowIndex_lt I i (u:=(rowIndex I i).symm x) (v:=(rowIndex I i).symm y)).mp
    rwa [Equiv.apply_symm_apply,Equiv.apply_symm_apply]

def colStrip (d : ℝ) (j : B I) : FanSample.Strip (colSize j) where
  station z := (orderL I (colSite j z)).val
  profile z := (Profile.station d (colSite j z) j).2
  ordered := by
    intro x y h
    apply (colIndex_lt I j (u:=(colIndex I j).symm x) (v:=(colIndex I j).symm y)).mp
    rwa [Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem rowFits (i : A I) (h : |d| ≤ 3) (z : Fin (rowSize i)) :
    Fits ((rowStrip d i).profile z) := (Fits.station i (rowSite i z) h).1
theorem colFits (j : B I) (h : |d| ≤ 3) (z : Fin (colSize j)) :
    Fits ((colStrip d j).profile z) := (Fits.station (colSite j z) j h).2

#print axioms rowFits
#print axioms colFits

end TriangleTree.FanSample
