import SolverBookPlace
import SolverBookWings
import SolverBookSpine
import SolverBookBinding

noncomputable section
namespace TriangleTree.Book.Attach
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleMount.AcyclicStress Finset
open scoped Classical
set_option maxHeartbeats 360000
set_option synthInstance.maxSize 512

open SaddleKin (V coords point)
open Comparisons Comparisons.Wing Balance.Zigzag

variable {k : ℕ} (I : SingleCut.Instance k) {r σ : ℝ}
    (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I)))
    {α c : Cut (Fintype.card (A I)) → ℝ}
    {β d : Cut (Fintype.card (B I)) → ℝ} {p q : V}
    (x : A I) (y : B I)
    {z g : ℝ}

open SaddleShell (Placement)

def compose (f h : Placement) : Placement where
  f p := f.f (h.f p)
  cont := f.cont.comp h.cont
  rigid p q := by rw [f.rigid,h.rigid]
  affine p q t := by rw [h.affine,f.affine]

def placeL (w : Angles σ α c) (s : Opening (footL I S) (footR I T) σ z g) (x : A I) :
    Placement :=
  compose (s.regular (binding I S T)).place
    (wingPlace (leftChain (K:=I) S) .left (orderL I) r w x)

def placeR (w : Angles σ β d) (y : B I) : Placement :=
  wingPlace (rightChain (K:=I) T) .right (orderR I) r w y

theorem placeL_eval (w : Angles σ α c) (s : Opening (footL I S) (footR I T) σ z g) (p : V) :
    (placeL I S T w s x).f (coords p) =
      coords ((spine (footL I S) (footR I T) σ z g).move (turnL I S σ α c x p)) := rfl

theorem placeR_eval (w : Angles σ β d) (q : V) :
    (placeR I T w y).f (coords q) = coords (turnR I T σ β d y q) := rfl

#print axioms placeL_eval
#print axioms placeR_eval
end TriangleTree.Book.Attach
