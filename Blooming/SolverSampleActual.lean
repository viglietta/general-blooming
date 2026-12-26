import SolverSampleChartRead
import SolverBookSource

noncomputable section
namespace TriangleTree.FanSample
open SaddleKin Crossing
open scoped Classical
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512

open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge
open FiniteDrawing.Compile.Serial (Computes)
open Comparisons Comparisons.Wing Book.Attach

section
variable {k : ℕ} {K : SingleCut.Instance k} {r : ℝ}

def rowPoint (S : Space r (Fintype.card (A K))) (d : ℝ) (i : A K) (j : B K) (b : Bool) : V :=
  let u := (orderL K i).val
  let p := (Profile.station d i j).1
  point .left r u (orderR K j).val ((leftChain (K:=K) S).slope u / reach r) p (atEnd p b)

def colPoint (S : Space r (Fintype.card (B K))) (d : ℝ) (i : A K) (j : B K) (b : Bool) : V :=
  let u := (orderR K j).val
  let p := (Profile.station d i j).2
  point .right r u (orderL K i).val ((rightChain (K:=K) S).slope u / reach r) p (atEnd p b)

theorem rowPlane (S : Space r (Fintype.card (A K))) (d : ℝ) (i : A K) (j : B K) (b : Bool) :
    let u := (orderL K i).val
    Side.left.plane (center u) (tangent r u) (r^10) ((leftChain (K:=K) S).slope u / reach r)
      (rowPoint S d i j b) :=
  on_plane .left

theorem colPlane (S : Space r (Fintype.card (B K))) (d : ℝ) (i : A K) (j : B K) (b : Bool) :
    let u := (orderR K j).val
    Side.right.plane (center u) (tangent r u) (r^10) ((rightChain (K:=K) S).slope u / reach r)
      (colPoint S d i j b) :=
  on_plane .right
end

variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
  {r d : Ω → ℝ} {i : ∀ x, A (I x)} {j : ∀ x, B (I x)}
variable {b : Ω → Bool} (h : Computes s (fun x => NCLWord.encode (I x)))
  (ord : ∀ x, Serial.Policy (I x)) (a : Scalar s r) (c : Scalar s d)
  (u : Computes s (fun x => Serial.code (i x))) (v : Computes s (fun x => Serial.code (j x)))
  (w : Computes s (fun x => [b x]))

include h ord a c u v w

theorem rowPoint_read (S : ∀ x, Space (r x) (Fintype.card (A (I x)))) :
    VectorData s (fun x => rowPoint (S x) (d x) (i x) (j x) (b x)) :=
  point_read .left a (orderL_read h (i:=i) u) (orderR_read h (i:=j) v)
    (Book.Attach.readL h ord S a (i:=i) u).rate (profiles_read h ord (i:=i) (j:=j) u v c).1 w

theorem colPoint_read (S : ∀ x, Space (r x) (Fintype.card (B (I x)))) :
    VectorData s (fun x => colPoint (S x) (d x) (i x) (j x) (b x)) :=
  point_read .right a (orderR_read h (i:=j) v) (orderL_read h (i:=i) u)
    (Book.Attach.readR h S a (i:=j) v).rate (profiles_read h ord (i:=i) (j:=j) u v c).2 w

#print axioms rowPoint_read
#print axioms colPoint_read

end TriangleTree.FanSample
