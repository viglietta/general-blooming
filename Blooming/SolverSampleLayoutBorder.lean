import SolverSampleLayoutChosen
import SolverBookOutputClosure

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

open Output
variable (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I)))
    (s : Interval) (l : A I → Interval) (t : B I → Interval)

theorem list_bevel :
    listL (I:=I) S T s l (2*Fintype.card (A I)) = coords
      (trim (trim (SaddleKin.point (listL (I:=I) S T s l (2*Fintype.card (A I)-1)))
        (rim I S T s.l) (1/2)) (footL I S) (1/4)) := by
  have a := long_chain (leftChain (K:=I) S)
  simp only [listL,left]
  rw [ite_eq_right (lt_irrefl _),ite_eq_left True.intro,bevel]
  rw [ite_eq_left (by omega : 2*Fintype.card (A I)-1 < 2*Fintype.card (A I)),
    own_index,old_at _ _ _ _ le_rfl]
  rfl

theorem list_last :
    listL (I:=I) S T s l (2*Fintype.card (A I)+3) =
      coords (trim (footR I T) (topL I S) s.l) := by
  rw [listL,left,ite_eq_right (by omega),ite_eq_right (by omega)]
  change coords (line _ _ (2*Fintype.card (A I)+2)) = _
  rw [tail_index]
  rfl

theorem end_mark (g : ℝ) (b : Bool) :
    endMark (old (rightChain (K:=I) T) .right r (footL I S))
      (fractions (orderR I) (fun j => flip (t j)) (flip s) s.l) g (Fintype.card (B I)) b =
    bridge (rim I S T s.l) (footL I S) (topR I T) g b := by
  rw [endMark,opp_index,old_end,old_at _ _ _ _ (Nat.zero_le _),flip,reverse]
  rfl

theorem list_inside (g : ℝ) :
    listR (I:=I) S T s t g (2*Fintype.card (B I)+2) =
    coords (bridge (rim I S T s.l) (footL I S) (topR I T) g false) := by
  rw [listR,right,ite_eq_right (by omega),decide_eq_false (by omega),end_mark]

theorem list_outside (g : ℝ) :
    listR (I:=I) S T s t g (2*Fintype.card (B I)+3) =
    coords (bridge (rim I S T s.l) (footL I S) (topR I T) g true) := by
  rw [listR,right,ite_eq_right (by omega),decide_eq_true rfl,end_mark]

def scaled := bevelScale (footL I S) (footR I T) (topR I T) s.l

def drawing : CutBook I where
  rows := l
  cols := t
  left := listL (I:=I) S T s l
  right := listR (I:=I) S T s t (scaled (I:=I) S T s)

theorem closure (w : |δ| ≤ 3)
    (p : Fractions (Fintype.card (A I)) (fractions (orderL I) l s s.l))
    (q : Fractions (Fintype.card (B I))
      (fractions (orderR I) (fun i => flip (t i)) (flip s) s.l))
    (g : 0 < scaled (I:=I) S T s ∧ scaled (I:=I) S T s < 1) :
    Closure (drawing (I:=I) S T s l t) S T w s :=
  ⟨pinsLeft w p,pinsRight w q g.1 g.2,list_bevel S T s l,list_last S T s l,
    list_inside S T s t _,list_outside S T s t _⟩

#print axioms closure
end Layout
end TriangleTree.Book.Clear.Order
