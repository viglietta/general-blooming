import SolverBookSites
import SolverBookPrepare
import SolverSamplePanel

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
    (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I)))
    (w : |δ| ≤ 3) (lo : r^2 ≤ δ) (i : A I) (j : B I)
    {P Q : V}

def rowRate := (Attach.leftChain (K:=I) S).slope (orderL I i).val / Attach.reach r
def colRate := (Attach.rightChain (K:=I) T).slope (orderR I j).val / Attach.reach r
def leftAt := roll .left r (orderL I i).val (rowRate S i)
def rightAt := roll .right r (orderR I j).val (colRate T j)
def stopL := FanSample.flat .left r (orderL I i).val (rowRate S i)
def stopR := FanSample.flat .right r (orderR I j).val (colRate T j)

include lo

theorem scenario (p : (rowChart S T w i).contains P) (q : (colChart S T w j).contains Q) :
    ∃ L R : Twelve.Rail r, Prepared L R (entry I i j) (P.y,P.z) (Q.x,Q.z) ∧
      (∀ s, leftAt S i s P = Front.move .left L s (P.y,P.z)) ∧
      (∀ t, rightAt T j t Q = Front.move .right R t (Q.x,Q.z)) ∧
      stopL S i = Front.flat .left L ∧ stopR T j = Front.flat .right R := by
  let k := (orderL I i).isLt
  let l := (orderR I j).isLt
  obtain ⟨t,a,b,x,h⟩ := panel (Attach.rows I) S T .left k (rowStrip δ i)
    (rowFits i w) (fun m => (orderR I (rowSite i m)).isLt) (rowLen i) p
  obtain ⟨u,c,d,y,e⟩ := panel (Attach.cols I) T S .right l (colStrip δ j)
    (colFits j w) (fun m => (orderL I (colSite j m)).isLt) (colLen j) q
  let L := Attach.bar (Attach.rows I) S .left k t a b
  let R := Attach.bar (Attach.cols I) T .right l u c d
  refine ⟨L,R,?_,?_,?_,rfl,rfl⟩
  · exact prepare (P:=P) (Q:=Q)
      (Attach.bar_sound (Attach.rows I) S .left k t a b)
      (Attach.bar_sound (Attach.cols I) T .right l u c d) rfl rfl x y
      (Distributed.rect_bands (padded I) (selector I) (Twelve.marked I) i j).2.2
      (row_field S T w lo i j p) (col_field S T w lo i j q)
  · intro s
    exact roll_move (Attach.rows I) S .left k h s
  intro s
  exact roll_move (Attach.cols I) T .right l e s

#print axioms scenario
end TriangleTree.Book.Clear
