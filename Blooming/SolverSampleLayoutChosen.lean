import SolverSampleLayoutMarks
import SolverSampleLayoutPins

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
    (s : Interval)

def listL (l : A I → Interval) (i : ℕ) :=
  coords (left (old (leftChain (K:=I) S) .left r (footR I T))
    (fractions (orderL I) l s s.l) (Fintype.card (A I)) i)

def listR (t : B I → Interval) (g : ℝ) (i : ℕ) :=
  coords (right (old (rightChain (K:=I) T) .right r (footL I S))
    (fractions (orderR I) (fun j => flip (t j)) (flip s) s.l) g (Fintype.card (B I)) i)
end

theorem pinsLeft (w : |δ| ≤ 3)
    (h : Fractions (Fintype.card (A I)) (fractions (orderL I) l s s.l)) :
    PinsL S T w s l (listL (I:=I) S T s l) := by
  have a := long_chain (leftChain (K:=I) S)
  constructor
  · rw [listL,left,ite_eq_left (by omega),at_start h,old_at _ _ _ _ (Nat.zero_le _)]
    rfl
  · intro i
    have := (orderL I i).isLt
    rw [listL,left,ite_eq_left (by omega),near_index]
    rfl
  · intro i
    have := (orderL I i).isLt
    rw [listL,left,ite_eq_left (by omega),far_index]
    rfl
  · rw [listL,upper,left,ite_eq_right (by omega),ite_eq_right (by omega),Nat.add_sub_cancel,own_index]
    rfl
  · rw [listL,upper,left,ite_eq_right (by omega),ite_eq_right (by omega),Nat.add_sub_cancel,opp_index]
    rfl
  exact left_geometry (original _ .left _ _ S.pos
    (other .left (rows I) S (cols I) T (d':=.right) (by intro e; cases e))) h (old_inside _ _ _ _)

theorem pinsRight (w : |δ| ≤ 3)
    (h : Fractions (Fintype.card (B I))
      (fractions (orderR I) (fun i => flip (t i)) (flip s) s.l))
    {g : ℝ} (a : 0 < g) (b : g < 1) :
    PinsR S T w s t (listR (I:=I) S T s t g) := by
  constructor
  · rw [listR,right,ite_eq_left (Nat.zero_le _),at_start h,old_at _ _ _ _ (Nat.zero_le _)]
    rfl
  · intro i
    have := (orderR I i).isLt
    rw [listR,right,ite_eq_left (by omega),near_index,flip,reverse]
    rfl
  · intro i
    have := (orderR I i).isLt
    rw [listR,right,ite_eq_left (by omega),far_index,flip,reverse]
    rfl
  · rw [listR,upper,right,ite_eq_left (by omega),own_index,flip,reverse]
    rfl
  · rw [listR,upper,right,ite_eq_left (by omega),opp_index,flip,reverse]
    rfl
  exact right_geometry (original _ .right _ _ T.pos
    (other .right (cols I) T (rows I) S (d':=.left) (by intro e; cases e))) h
      (old_inside _ _ _ _) a b

#print axioms pinsLeft
#print axioms pinsRight
end Layout
end TriangleTree.Book.Clear.Order
