import SolverBookCompact
import SolverBookPose
import SolverBookRodrigues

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
variable {n : ℕ} {I : SingleCut.Instance n} {r : ℝ}
    (S : Space r (Fintype.card (A I))) (T : Space r (Fintype.card (B I)))

open SaddleShell (Point Placement)
open Attach
variable (v : Blade I → ℝ) (θ : ℝ)

def unaltered : Placement where
  f := id
  cont := continuous_id
  rigid _ _ := rfl
  affine _ _ _ := rfl

def press (d : Side) (r : ℝ) (i : ℕ) (a t : ℝ) : Placement :=
  rollPlace (d.axis (r^10) a) (FanSample.hinge d r (interceptAt r (d.base 1) i) a 0) t

theorem press_apply (d : Side) (r : ℝ) (i : ℕ) (a t : ℝ) (p : V) :
    (press d r i a t).f (coords p) = coords (roll d r i a t p) := rfl

def localL : Option (A I) → Placement
  | none => unaltered
  | some i => press .left r (orderL I i).val (rowRate S i) (v (.inl i))

def localR : Option (B I) → Placement
  | none => unaltered
  | some j => press .right r (orderR I j).val (colRate T j) (v (.inr j))

def spatialL (i : Option (A I)) : Placement :=
  compose (opened (binding I S T) θ) (localL S v i)

theorem spatialL_apply (i : Option (A I)) (p : Point) :
    (spatialL S T v θ i).f p =
    coords ((swing (footL I S) (footR I T) θ).move (SaddleKin.point ((localL S v i).f p))) := rfl

variable {X : Type} [TopologicalSpace X] {q : X → Blade I → ℝ} {f : X → ℝ}
    {p : X → Point} (hp : Continuous p) (hq : Continuous q) (hf : Continuous f)

include hp hq

theorem localL_cont (i : Option (A I)) :
    Continuous fun x => (localL S (q x) i).f (p x) := by
  cases i with
  | none => exact hp
  | some i =>
    exact roll_cont .left r (orderL I i).val (rowRate S i)
      ((continuous_apply (.inl i : Blade I)).comp hq) hp

theorem localR_cont (j : Option (B I)) :
    Continuous fun x => (localR T (q x) j).f (p x) := by
  cases j with
  | none => exact hp
  | some j =>
    exact roll_cont .right r (orderR I j).val (colRate T j)
      ((continuous_apply (.inr j : Blade I)).comp hq) hp

include hf in
theorem spatialL_cont (i : Option (A I)) :
    Continuous fun x => (spatialL S T (q x) (f x) i).f (p x) :=
  by
    have u := swing_cont (footL I S) (footR I T) hf (localL_cont S hp hq i)
    exact u

#print axioms localR_cont
#print axioms spatialL_cont
end TriangleTree.Book.Clear
