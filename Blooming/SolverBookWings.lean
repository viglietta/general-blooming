import SolverBookProduct
import SolverBookMachine

noncomputable section
namespace TriangleTree.Book.Attach
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleMount.AcyclicStress Finset
open scoped Classical
set_option maxHeartbeats 360000
set_option synthInstance.maxSize 512

open SaddleKin (V)
open Comparisons Comparisons.Wing Balance.Zigzag

variable {k : ℕ} (I : SingleCut.Instance k) {r σ : ℝ}
    (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I)))
    {α c : Cut (Fintype.card (A I)) → ℝ}
    {β d : Cut (Fintype.card (B I)) → ℝ} {p q : V}
    (x : A I) (y : B I)

def abscissa := ((orderL I x).val:ℝ)+1
def ordinate := ((orderR I y).val:ℝ)+1

def turnL (σ : ℝ) (α c : Cut (Fintype.card (A I)) → ℝ) (x : A I) :=
  wingMove (orderL I) (leftChain (K:=I) S) .left r σ α c x

def turnR (σ : ℝ) (β d : Cut (Fintype.card (B I)) → ℝ) (y : B I) :=
  wingMove (orderR I) (rightChain (K:=I) T) .right r σ β d y

def heightL (α : Cut (Fintype.card (A I)) → ℝ) (x : A I) :=
  2 * SaddleMount.AcyclicStress.lift (lever (orderL I) (leftChain (K:=I) S)) α x

def heightR (β : Cut (Fintype.card (B I)) → ℝ) (y : B I) :=
  2 * SaddleMount.AcyclicStress.lift (lever (orderR I) (rightChain (K:=I) T)) β y

theorem height_gap (z : ℝ) (t : Pattern.Edge (links I)) :
    (actual I S T).gap α β z t =
      heightL I S α ((plan I).l t) + heightR I T β ((plan I).r t) - z := by
  rw [actual_gap,mul_add]
  rfl

include S T in
theorem in_range (a : 0 ≤ σ) (b : 2*σ ≤ r^44) :
    Range r (abscissa I x) (ordinate I y) σ :=
  ⟨⟨S.toSmall,bounds S (orderL I x).isLt,bounds T (orderR I y).isLt⟩,a,b⟩

include T in
theorem movementL (a : 0 ≤ σ) (b : 2*σ ≤ r^44) (w : Angles σ α c)
    (u : Initial r (abscissa I x) (ordinate I y) p) :
    Change r σ p (turnL I S σ α c x p) (heightL I S α x) := by
  have t := movement (orderL I) (rows I) S .left x (in_range I S T x y a b) rfl w u
  simp only [SaddleKin.Side.base,one_mul] at t
  unfold turnL heightL leftChain
  exact t

include S in
theorem movementR (a : 0 ≤ σ) (b : 2*σ ≤ r^44) (w : Angles σ β d)
    (u : Initial r (abscissa I x) (ordinate I y) q) :
    Change r σ q (turnR I T σ β d y q) (-heightR I T β y) := by
  have t := movement (orderR I) (cols I) T .right y (in_range I S T x y a b) rfl w u
  simp only [SaddleKin.Side.base,neg_one_mul,mul_neg] at t
  unfold turnR heightR rightChain
  exact t

#print axioms height_gap
#print axioms movementL
#print axioms movementR
end TriangleTree.Book.Attach
