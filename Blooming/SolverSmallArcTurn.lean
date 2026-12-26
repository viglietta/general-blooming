import SolverSmallArcTangent
import SolverSmallArcSpin

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

namespace SweepTest
open SaddleShell (Point)
variable {J ι : Type}

open SaddleKin (V point coords sub add sm cross transform turn U B)
open Book.Clear (swing)
open Book.Attach.Backbone (direction)
open Real (sin cos)
variable {a b d h : V} {l r x y φ : ℝ}

def turnPath (w : Window) (d h : V) (p : J → Point) : Stroke J where
  interval := w
  base := p
  first i := coords (cross d (sub (point (p i)) h))
  second i := coords (cross d (cross d (sub (point (p i)) h)))

def turnAt (d h : V) (p : Point) (x y : ℝ) :=
  coords (add h (transform d x y (sub (point p) h)))

theorem at_turn (w : Window) (d h : V) (p : J → Point) (i : J) :
    (turnPath w d h p).atPair x y i = turnAt d h (p i) x y := by
  ext <;> simp only [turnPath,Stroke.atPair,turnAt,transform,add,sub,sm,
    point,coords,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

def rotate (d h : V) (l r : ℝ) (p : J → Point) := turnPath (hinge d l r) d h p
def sweep (a b : V) (φ : ℝ) (p : J → Point) := turnPath (spine φ) (direction a b) a p

theorem rotate_at (p : J → Point) (u : ℝ) :
    (rotate d h l r p).atPair (U d u) (B d u) =
      fun i => coords (turn d h u (point (p i))) := by
  funext i
  apply at_turn

theorem sweep_at (p : J → Point) (θ : ℝ) :
    (sweep a b φ p).atPair (sin θ) (1 - cos θ) =
      fun i => coords ((swing a b θ).move (point (p i))) := by
  funext i
  apply at_turn

#print axioms rotate_at
#print axioms sweep_at

end SweepTest
end TriangleTree.SmallTest
