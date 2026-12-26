import SolverFanWriteSupport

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

namespace Read
variable (h : Computes s (fun x => NCLWord.encode (I x)))
    (a : Read s M) (t : Scalar s μ) (f : ∀ x, (M x).Fits (μ x))
include h a t

theorem row_data :
    Block.Read (family s (fun x => A (I x))) (fun y => ((M y.1).wrap (f y.1)).rows y.2) := by
  let c := labels (fun x => A (I x))
  have v := Computes.outer s c
  exact a.rows.write (t.lift Sigma.fst v) (fun y => (f y.1).row y.2)
    (fun y => fan (M y.1).L.shape ((M y.1).row y.2).shape
      ((support .left (orderL (I y.1))).atSide (some y.2)) true (μ y.1) ((M y.1).ψ y.2))
    (fun y => fan_bound _ _ ((support .left (orderL (I y.1))).atSide (some y.2))
      true (f y.1).L ((f y.1).row y.2) ((f y.1).rows y.2))
    ((a.west.shape.lift Sigma.fst v).fan_offsets a.rows.shape
      (fun y => (support .left (orderL (I y.1))).atSide (some y.2))
      (onLeft h) (t.lift Sigma.fst v) a.row true)

theorem col_data :
    Block.Read (family s (fun x => B (I x))) (fun y => ((M y.1).wrap (f y.1)).cols y.2) := by
  let c := labels (fun x => B (I x))
  have v := Computes.outer s c
  exact a.cols.write (t.lift Sigma.fst v) (fun y => (f y.1).col y.2)
    (fun y => fan (M y.1).R.shape ((M y.1).col y.2).shape
      ((support .right (orderR (I y.1))).atSide (some y.2)) false (μ y.1) ((M y.1).χ y.2))
    (fun y => fan_bound _ _ ((support .right (orderR (I y.1))).atSide (some y.2))
      false (f y.1).R ((f y.1).col y.2) ((f y.1).cols y.2))
    ((a.east.shape.lift Sigma.fst v).fan_offsets a.cols.shape
      (fun y => (support .right (orderR (I y.1))).atSide (some y.2))
      (onRight h) (t.lift Sigma.fst v) a.col false)

theorem profile : Casing.Read s (fun x => (M x).wrap (f x)) :=
  ⟨a.west_data h t f,a.east_data h t f,a.row_data h t f,a.col_data h t f⟩

theorem position :
    VectorData (family s (fun x => Casing.Site (I x)))
      (fun y => point (((M y.1).wrap (f y.1)).position y.2)) :=
  (a.profile h t f).position

#print axioms position
end Read
end Template
end TriangleTree.Book.Jacket
