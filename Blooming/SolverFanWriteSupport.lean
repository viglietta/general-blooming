import SolverFanWriteMounted
import SolverFanWritePaint
import SolverFanWritePosition
import SolverSampleShellTemplate

noncomputable section
namespace TriangleTree.Book.Jacket
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open Complexity Bridge.GateInit Bridge
open FiniteDrawing.Compile.Serial (Computes)
open Serial (labels code Listed)
open Output (family vector_lift vector_cases vector_eq)
open SaddleShell (Point mix3)
open SaddleKin (V point coords)
open scoped Classical
set_option maxHeartbeats 230000
set_option synthInstance.maxSize 512
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 100000
variable {X : Type} {s : X → Word}
  {μ : X → ℝ} {n : X → ℕ}

open SaddleShell (Placement Side)
variable {Y : Type} {v : Y → Word} {m : X → ℕ} {φ : X → ℝ}
open Comparisons Comparisons.Wing FanSample
open Layout (support)
open Spread
namespace Template
variable {k : X → ℕ} {I : ∀ x, SingleCut.Instance (k x)}
    {M : ∀ x, Template (I x)}

structure Read (s : X → Word) (M : ∀ x, Template (I x)) : Prop where
  west : Mounted.Read s (fun x => (M x).L)
  east : Mounted.Read s (fun x => (M x).R)
  rows : Mounted.Read (family s (fun x => A (I x))) (fun y => (M y.1).row y.2)
  cols : Mounted.Read (family s (fun x => B (I x))) (fun y => (M y.1).col y.2)
  spine : PhaseData s (fun x => (M x).φ)
  row : PhaseData (family s (fun x => A (I x))) (fun y => (M y.1).ψ y.2)
  col : PhaseData (family s (fun x => B (I x))) (fun y => (M y.1).χ y.2)

variable (h : Computes s (fun x => NCLWord.encode (I x)))
include h

theorem onLeft :
    Count (family s (fun x => A (I x))) (fun y =>
      ((support .left (orderL (I y.1))).atSide (some y.2)).val) :=
  let c := labels (fun x => A (I x))
  Count.mul (Count.const _ 2) (orderL_read (h.weaken c) (i:=fun y => y.2)
    (Computes.inner s c))
theorem onRight :
    Count (family s (fun x => B (I x))) (fun y =>
      ((support .right (orderR (I y.1))).atSide (some y.2)).val) :=
  let c := labels (fun x => B (I x))
  Count.mul (Count.const _ 2) (orderR_read (h.weaken c) (i:=fun y => y.2)
    (Computes.inner s c))

theorem baseL : Count s (fun x => ((support .left (orderL (I x))).atSide none).val) :=
  Count.add (Count.mul (Count.const s 2) (Serial.board h).1.card) (Count.const s 1)
theorem baseR : Count s (fun x => ((support .right (orderR (I x))).atSide none).val) :=
  Count.mul (Count.const s 2) (Serial.board h).2.1.card

namespace Read
variable (a : Read s M) (t : Scalar s μ) (f : ∀ x, (M x).Fits (μ x))
include a t

theorem east_data : Block.Read s (fun x => ((M x).wrap (f x)).R) := by
  let o := labels (fun x => B (I x))
  refine a.east.write t (fun x => (f x).R)
    (fun x => right (orderR (I x)) (M x).χ (μ x) (M x).φ)
    (fun x => right_bound (orderR (I x)) _ (f x).seam (f x).cols) ?_
  exact Layout.record (L:=fun x => support .right (orderR (I x)))
    (shaft:=fun x => tilt false (μ x) (M x).φ (M x).χ)
    (loose:=fun x _ => sign false * (μ x)^10)
    (Serial.board h).2.1 (baseR h) (onRight h)
    ((read_sign s false).neg.mul (a.spine.offset_reader t))
    ((read_sign _ false).neg.mul (a.col.offset_reader (t.lift Sigma.fst (Computes.outer s o))))
    (((read_sign s false).mul (t.pow 10)).lift Sigma.fst (Computes.outer s (labels
      (fun x => Casing.RightIndex (I x)))))

theorem west_data : Block.Read s (fun x => ((M x).wrap (f x)).L) := by
  let o := labels (fun x => A (I x))
  let l := labels (fun x => Casing.LeftIndex (I x))
  have v := Computes.outer s l
  refine a.west.write t (fun x => (f x).L)
    (fun x => left (orderL (I x)) (orderR (I x)) (M x).L.shape (M x).R.shape
      (M x).ψ (μ x) (M x).φ)
    (fun x => left_bound (orderL (I x)) (orderR (I x)) _ _ _ (f x).L (f x).R
      (f x).seam (f x).rows) ?_
  refine Layout.record (L:=fun x => support .left (orderL (I x)))
    (shaft:=fun x => tilt true (μ x) (M x).φ (M x).ψ)
    (loose:=fun x => leftFree (orderL (I x)) (orderR (I x)) (M x).L.shape (M x).R.shape
      (μ x) (M x).φ)
    (Serial.board h).1 (baseL h) (onLeft h)
    ((read_sign s false).neg.mul (a.spine.offset_reader t))
    ((read_sign _ true).neg.mul (a.row.offset_reader (t.lift Sigma.fst (Computes.outer s o)))) ?_
  exact (a.east.shape.lift Sigma.fst v).side (a.west.shape.lift Sigma.fst v)
    (fun y => (support .right (orderR (I y.1))).atSide none)
    (fun y => (support .left (orderL (I y.1))).atSide none)
    ((baseR h).weaken l) ((baseL h).weaken l) (t.lift Sigma.fst v) (a.spine.lift Sigma.fst v)
    false true true (fun y => y.2) (Computes.inner s l)

#print axioms west_data
#print axioms east_data
end Read
end Template
end TriangleTree.Book.Jacket
