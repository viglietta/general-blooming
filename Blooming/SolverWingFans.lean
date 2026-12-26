import SolverFanRows
import SolverWingAssembly

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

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
open SaddleMount.DividerPose (slope)
open Blade (Chain Isometric)

abbrev Data (I : SingleCut.Instance k) := Room (Bits I) (Rows I)

def rotateL (r i a s : ℝ) : Placement :=
  rollPlace (leftD (r^10) a)
    (leftH (1/r^3) (r^10) (intercept i (slope r i) (1/r^3) (r^10)) a 0) (r^27*s/2)

def rotateR (r j a s : ℝ) : Placement :=
  rollPlace (rightD (r^10) a)
    (rightH (1/r^3) (r^10) (intercept j (slope r j) (-(1/r^3)) (r^10)) a 0) (r^27*s/2)

def rowTurn (S : Space r (Fintype.card (A I))) (i : A I) (s : ℝ) :=
  rotateL r (abscissa I i) ((leftChain (K:=I) S).slope (orderL I i).val/Book.Attach.reach r) s

def colTurn (T : Space r (Fintype.card (B I))) (j : B I) (s : ℝ) :=
  rotateR r (ordinate I j) ((rightChain (K:=I) T).slope (orderR I j).val/Book.Attach.reach r) s

variable {ι : Type}

structure Fans (I : SingleCut.Instance k) (f : ι → Face) where
  left : ∀ i : A I, Chain (rowTurns i)
  right : ∀ j : B I, Chain (colTurns j)
  addrL : ∀ i : A I, Fin (rowTurns i+1) → ι
  addrR : ∀ j : B I, Fin (colTurns j+1) → ι
  faceL : ∀ i k, (left i).face k = f (addrL i k)
  faceR : ∀ j k, (right j).face k = f (addrR j k)
  separate : ∀ i j k l, addrL i k ≠ addrR j l

namespace Fans
variable {f : ι → Face} (M : Fans I f)

def cost (r : ℝ) : A I ⊕ B I → ℝ
  | .inl i => (M.left i).pose.cost (1/r^40) (r^44)
  | .inr j => (M.right j).pose.cost (1/r^40) (r^44)

structure Working (M : Fans I f) (w : Assembly I S T) (b : BoardSize I r (bound I))
    (p : Data I) : Prop where
  signals : ClosedBox p
  energy : ∀ i, M.cost r i ≤ 10000
  sameL : ∀ i, Isometric (M.left i).pose (rowChart S T b.modest i).chain.pose
  sameR : ∀ j, Isometric (M.right j).pose (colChart S T b.modest j).chain.pose
  rootL : ∀ i, (M.left i).face 0 =
    transport (w.L i) (transport (rowTurn S i (FreeNet.readL p i)) ((rowChart S T b.modest i).chain.face 0))
  rootR : ∀ j, (M.right j).face 0 =
    transport (w.R j) (transport (colTurn T j (FreeNet.readR p j)) ((colChart S T b.modest j).chain.face 0))

#print axioms cost
end Fans
end TriangleTree.Crossing
