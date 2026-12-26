import SolverSampleClipSides

noncomputable section
namespace TriangleTree.Book.Clear
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleKin (V Side coords)
open SaddleMount
open Crossing FanSample
open scoped Classical
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512

open Comparisons Comparisons.Wing
variable {n : ℕ} {I : SingleCut.Instance n} {r δ : ℝ}
    {S : Space r (Fintype.card (A I))} {T : Space r (Fintype.card (B I))}
    {v : Blade I → ℝ} {P Q : V}

open Attach Deck
open FanSample.Clip (Interval)

namespace Windows
variable (w : |δ| ≤ 3) {s t : Interval} {x y : ℝ}

def Limits (r u x : ℝ) := -(r^10) ≤ 2*x ∧ x ≤ u
def Phase (r u x y : ℝ) := 2*|y| ≤ r^10 ∨ x = u

theorem trimRows (i j : A I) (l : (orderL I j).val < (orderL I i).val)
    (far : t.u < 1) (X : Limits r (stopL S i) x) (Y : Limits r (stopL S j) y)
    (d : Phase r (stopL S i) x y) (p : (rowTrim S T w i s).contains P)
    (q : (rowTrim S T w j t).contains Q) :
    leftAt S i x P ≠ leftAt S j y Q := by
  intro e
  obtain ⟨u,z⟩ := Junction.rows_separate S T w i j l (rowOld S T w i p) (rowOld S T w j q) X.1 X.2 d e
  have m : coords (leftAt S j y Q) ∈ Junction.deck (rows I) S T .left (cols I) :=
    subset_convexHull ℝ _ (.inl ⟨_,(orderL I i).isLt.le,congrArg coords (e.symm.trans z)⟩)
  have b := Junction.row_support S T w j (rowOld S T w j q) Y.1 Y.2 m
  rw [u] at z
  have y : Q = (rowChart S T w j).pivot := b.2.symm.trans (e.symm.trans z)
  exact Clip.no_pivot (rowChart S T w j) t (rowCycle S T w j) (y ▸ q) far
theorem trimCols (i j : B I) (l : (orderR I j).val < (orderR I i).val)
    (far : 0 < t.l) (X : Limits r (stopR T i) x) (Y : Limits r (stopR T j) y)
    (d : Phase r (stopR T i) x y) (p : (colTrim S T w i s).contains P)
    (q : (colTrim S T w j t).contains Q) :
    rightAt T i x P ≠ rightAt T j y Q := by
  intro e
  obtain ⟨u,z⟩ := Junction.cols_separate S T w i j l (colOld S T w i p) (colOld S T w j q) X.1 X.2 d e
  have m : coords (rightAt T j y Q) ∈ Junction.deck (cols I) T S .right (rows I) :=
    subset_convexHull ℝ _ (.inl ⟨_,(orderR I i).isLt.le,congrArg coords (e.symm.trans z)⟩)
  have b := Junction.col_support S T w j (colOld S T w j q) Y.1 Y.2 m
  rw [u] at z
  have y : Q = (colChart S T w j).apex := b.2.symm.trans (e.symm.trans z)
  exact Clip.no_apex (colChart S T w j) t (colCycle S T w j) (y ▸ q) far

#print axioms trimRows
#print axioms trimCols
end Windows
end TriangleTree.Book.Clear
