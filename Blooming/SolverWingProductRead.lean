import SolverWingSelected

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 180000

open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Pattern Comparisons.Wing
open Book.Attach Balance.Zigzag
open SaddleShell (Placement)
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

variable {k : ℕ} {I : SingleCut.Instance k} {r H : ℝ}
  {S : Space r (Fintype.card (A I))} {T : Space r (Fintype.card (B I))}

open FanSample (rowTurns colTurns rowChart colChart bound rowSlot colSlot)
open SaddleKin (leftD rightD leftH rightH intercept)
open SaddleMount.DividerPose (Pivot Site)
open SaddleKin (V sq)
variable {U : Type} [TopologicalSpace U]

open scoped Classical
open SaddleKin (point coords)
open SaddleMount.DividerPose (slope)

def rowOrigin (S : Space r (Fintype.card (A I))) (i : A I) :=
  leftH (1/r^3) (r^10)
    (intercept (abscissa I i) (slope r (abscissa I i)) (1/r^3) (r^10))
    ((leftChain (K:=I) S).slope (orderL I i).val/Book.Attach.reach r) 0

def colOrigin (T : Space r (Fintype.card (B I))) (j : B I) :=
  rightH (1/r^3) (r^10)
    (intercept (ordinate I j) (slope r (ordinate I j)) (-(1/r^3)) (r^10))
    ((rightChain (K:=I) T).slope (orderR I j).val/Book.Attach.reach r) 0

namespace Hand
variable {n : ℕ} {d : SaddleKin.Side} {C : Balance.Chain n} (h : Hand U C d r)

def action (x : U) (l : List (Cut n)) (p : V) :=
  l.foldr (fun j q => (h.arm j).angle (supportAxis C d r j).o x q) p

theorem expand (u : 0 < r) (x : U) (l : List (Cut n)) (p : V) :
    h.action x l p =
      product (hingeTurn C d r (unit r) (h.input x) (h.facing x)) l p := by
  unfold action product
  simp_rw [h.exact_turn u]

end Hand

namespace Controls
variable (D : Controls U I S T) (x : U)

def leftFace (i : A I) (p : V) :=
  D.center.angle (footL I S) x
    (D.left.action x (incoming (orderL I) i) ((D.rows i).angle (rowOrigin S i) x p))

def rightFace (j : B I) (p : V) :=
  D.right.action x (incoming (orderR I) j) ((D.cols j).angle (colOrigin T j) x p)

def applyTo (g : V → V) (t : Face) : Face :=
  ⟨coords (g (point t.apex)),coords (g (point t.lo)),coords (g (point t.hi))⟩

theorem conversion (g : V → V) (A B : Placement)
    (v : ∀ p, coords (g p) = A.f (B.f (coords p))) (t : Face) :
    applyTo g t = transport A (transport B t) := by
  rw [applyTo,v,v,v]
  rfl

#print axioms conversion
end Controls
end TriangleTree.Crossing
