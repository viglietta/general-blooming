import SolverBookAngle
import SolverBookWriterBar

noncomputable section
namespace TriangleTree.Book.Clear.Writer
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge
open FiniteDrawing.Compile.Serial (Computes)
open SaddleKin (V Side coords)
open Comparisons Comparisons.Wing FanSample Attach
open scoped Classical
set_option maxHeartbeats 165000
set_option synthInstance.maxSize 512
variable {Ω : Type} {s : Ω → Word} {n : Ω → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
    {r t : Ω → ℝ} {P : Ω → V} {i : ∀ x, A (I x)} {j : ∀ x, B (I x)}
    (h : Computes s (fun x => NCLWord.encode (I x))) (ord : ∀ x, Serial.Policy (I x))
    (S : ∀ x, Space (r x) (Fintype.card (A (I x))))
    (T : ∀ x, Space (r x) (Fintype.card (B (I x))))
    (a : Scalar s r) (u : Computes s (fun x => Serial.code (i x)))
    (v : Computes s (fun x => Serial.code (j x)))

open SaddleKin (turn sub)
open SaddleMount.DividerPose (Pivot)
open Attach (Backbone)
variable {b c : Ω → V}

theorem turnStart (l : VectorData s b) (k : VectorData s c)
    (w : Scalar s t) (p : VectorData s P) (z : ∀ x, Backbone (r x) (b x) (c x))
    (g : ∀ x, 0 < t x) (m : ∀ x, t x ≤ r x^140) :
    VectorData s (fun x => (swing (b x) (c x) (startAngle (b x) (c x) (t x))).move (P x)) := by
  rw [show (fun x => (swing (b x) (c x) (startAngle (b x) (c x) (t x))).move (P x)) =
      (fun x => turn (sub (c x) (b x)) (b x) (t x) (P x)) from
    funext (fun x => chart_move (z x) (g x) (m x) (P x))]
  exact (k.minus l).motion l w p

theorem turnEnd (l : VectorData s b) (k : VectorData s c) (p : VectorData s P) :
    VectorData s (fun x => (swing (b x) (c x) Real.pi).move (P x)) := by
  have d := k.minus l
  have z := d.scale ((Scalar.one s).div d.square.sqrt)
  simp only [swing,Pivot.move,Real.sin_pi,Real.cos_pi,show (1:ℝ)- -1=2 by norm_num]
  exact l.plus (z.rotate (p.minus l) (Scalar.zero s) (Scalar.numeral s 2))

include h ord a

theorem spineStart (w : Scalar s t) (g : ∀ x, 0 < t x) (m : ∀ x, t x ≤ r x^140)
    (p : VectorData s P) :
    VectorData s (fun x => (swing (footL (I x) (S x)) (footR (I x) (T x))
      (startAngle (footL (I x) (S x)) (footR (I x) (T x)) (t x))).move (P x)) :=
  turnStart (leftFoot h ord S a) (rightFoot h T a) w p
    (r:=r) (fun x => binding (I x) (S x) (T x)) g m

theorem spineEnd (p : VectorData s P) :
    VectorData s (fun x => (swing (footL (I x) (S x)) (footR (I x) (T x))
      Real.pi).move (P x)) :=
  turnEnd (leftFoot h ord S a) (rightFoot h T a) p

#print axioms spineStart
#print axioms spineEnd
end TriangleTree.Book.Clear.Writer
