import SolverSampleLayoutPanel
import SolverBookShut

noncomputable section
namespace TriangleTree.Book.Clear.Order
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleKin (V Side coords)
open SaddleMount Crossing FanSample Deck Attach Balance.Zigzag
open scoped Classical
set_option maxHeartbeats 440000
set_option synthInstance.maxSize 512

namespace Layout
variable {n : ℕ} {d : Side}

open Comparisons Comparisons.Wing
open FanSample.Clip (Interval)
variable {I : SingleCut.Instance n} {r δ : ℝ}
    {S : Space r (Fintype.card (A I))} {T : Space r (Fintype.card (B I))}
    {w : |δ| ≤ 3} {s : Interval} {l : A I → Interval} {t : B I → Interval} {u : ℕ → Pt}

section
variable (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I)))
    (w : |δ| ≤ 3) (s : Interval)

structure PinsL (l : A I → Interval) (u : ℕ → Pt) : Prop where
  top : u 0 = coords (topL I S)
  near : ∀ i, u (2*(orderL I i).val) = coords (rowTrim S T w i (l i)).apex
  far : ∀ i, u (2*(orderL I i).val+1) = coords (rowTrim S T w i (l i)).pivot
  own : u (upper .left (Fintype.card (A I))) = coords (rim I S T s.l)
  opp : u (upper .left (Fintype.card (A I))+1) = coords (rim I S T s.u)
  geometry : Geometry u .left (Fintype.card (A I)) (leftPins S T)

structure PinsR (t : B I → Interval) (u : ℕ → Pt) : Prop where
  top : u 0 = coords (topR I T)
  near : ∀ i, u (2*(orderR I i).val) = coords (colTrim S T w i (t i)).pivot
  far : ∀ i, u (2*(orderR I i).val+1) = coords (colTrim S T w i (t i)).apex
  own : u (upper .right (Fintype.card (B I))) = coords (rim I S T s.u)
  opp : u (upper .right (Fintype.card (B I))+1) = coords (rim I S T s.l)
  geometry : Geometry u .right (Fintype.card (B I)) (rightPins S T)
end

def PinsL.page (p : PinsL S T w s l u) : LeftPage S T w s l :=
  panel u (long_chain (leftChain (K:=I) S)) p.geometry (orderL I)
    (fun i => by rw [p.near,p.far]; rfl) (by rw [p.own,p.opp]; rfl)

def PinsR.page (p : PinsR S T w s t u) : RightPage S T w s t :=
  panel u (long_chain (rightChain (K:=I) T)) p.geometry (orderR I)
    (fun i => by rw [p.near,p.far,Set.pair_comm]; rfl) (by rw [p.own,p.opp,Set.pair_comm]; rfl)

theorem PinsL.hub (p : PinsL S T w s l u) :
    face u (spine .left (Fintype.card (A I))) = coverL I S T s.l s.u := by
  change Face.mk (u 0) (u (upper .left (Fintype.card (A I)))) (u (upper .left (Fintype.card (A I))+1)) = _
  rw [p.top,p.own,p.opp]
  rfl

theorem PinsR.hub (p : PinsR S T w s t u) :
    face u (spine .right (Fintype.card (B I))) = coverR I S T s.l s.u := by
  change Face.mk (u 0) (u (upper .right (Fintype.card (B I))+1)) (u (upper .right (Fintype.card (B I)))) = _
  rw [p.top,p.own,p.opp]
  rfl

#print axioms PinsL.page
#print axioms PinsR.page
end Layout
end TriangleTree.Book.Clear.Order
