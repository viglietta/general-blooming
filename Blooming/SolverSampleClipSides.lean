import SolverSampleClipTips
import SolverSampleStage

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

section
variable (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I)))
    (w : |δ| ≤ 3)

theorem rowCycle (i : A I) : cyclic .left (rowChart S T w i).corners :=
  boundary_order (rows I) S .left (orderL I i).isLt (rowStrip δ i) (rowFits i w)
    (fun x => bounds T (orderR I (rowSite i x)).isLt) (rowLen i)

theorem colCycle (i : B I) : cyclic .right (colChart S T w i).corners :=
  boundary_order (cols I) T .right (orderR I i).isLt (colStrip δ i) (colFits i w)
    (fun x => bounds S (orderL I (colSite i x)).isLt) (colLen i)

def rowTrim (i : A I) (s : Interval) := Clip.blade (rowChart S T w i) s (rowCycle S T w i)
def colTrim (i : B I) (s : Interval) := Clip.blade (colChart S T w i) s (colCycle S T w i)

variable {s : Interval}

theorem rowOld (i : A I) (p : (rowTrim S T w i s).contains P) :
    (rowChart S T w i).contains P := Clip.sub _ _ _ p

theorem colOld (i : B I) (p : (colTrim S T w i s).contains P) :
    (colChart S T w i).contains P := Clip.sub _ _ _ p

end
namespace Stage
variable (h : Stage S T v) (w : |δ| ≤ 3) {s t : Interval}

include h

theorem trimRows (i j : A I) (l : (orderL I j).val < (orderL I i).val)
    (far : t.u < 1) (p : (rowTrim S T w i s).contains P)
    (q : (rowTrim S T w j t).contains Q) :
    leftAt S i (v (.inl i)) P ≠ leftAt S j (v (.inl j)) Q := by
  intro e
  obtain ⟨u,z⟩ := h.sameRows w i j l (rowOld S T w i p) (rowOld S T w j q) e
  have m : coords (leftAt S j (v (.inl j)) Q) ∈ Junction.deck (rows I) S T .left (cols I) :=
    subset_convexHull ℝ _ (.inl ⟨_,(orderL I i).isLt.le,congrArg coords (e.symm.trans z)⟩)
  have a := h.limits (.inl j)
  have b := Junction.row_support S T w j (rowOld S T w j q) a.1 a.2 m
  rw [u] at z
  have y : Q = (rowChart S T w j).pivot := b.2.symm.trans (e.symm.trans z)
  exact Clip.no_pivot (rowChart S T w j) t (rowCycle S T w j) (y ▸ q) far
theorem trimCols (i j : B I) (l : (orderR I j).val < (orderR I i).val)
    (far : 0 < t.l) (p : (colTrim S T w i s).contains P)
    (q : (colTrim S T w j t).contains Q) :
    rightAt T i (v (.inr i)) P ≠ rightAt T j (v (.inr j)) Q := by
  intro e
  obtain ⟨u,z⟩ := h.sameCols w i j l (colOld S T w i p) (colOld S T w j q) e
  have m : coords (rightAt T j (v (.inr j)) Q) ∈ Junction.deck (cols I) T S .right (rows I) :=
    subset_convexHull ℝ _ (.inl ⟨_,(orderR I i).isLt.le,congrArg coords (e.symm.trans z)⟩)
  have a := h.limits (.inr j)
  have b := Junction.col_support S T w j (colOld S T w j q) a.1 a.2 m
  rw [u] at z
  have y : Q = (colChart S T w j).apex := b.2.symm.trans (e.symm.trans z)
  exact Clip.no_apex (colChart S T w j) t (colCycle S T w j) (y ▸ q) far

#print axioms trimRows
#print axioms trimCols
end Stage
end TriangleTree.Book.Clear
