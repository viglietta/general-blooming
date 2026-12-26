import SolverFanWriteArray
import SolverFanWriteLeaf
import SolverSampleShellEmboss
import SolverBookWriterBar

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
set_option maxHeartbeats 360000
set_option synthInstance.maxSize 512
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 100000
variable {X : Type} {s : X → Word}
  {μ : X → ℝ} {n : X → ℕ}

open SaddleShell (Placement Side)
variable {Y : Type} {v : Y → Word} {m : X → ℕ} {φ : X → ℝ}
open Comparisons Comparisons.Wing FanSample
open SaddleKin (Frame)
open SaddlePolygon.Ortho (Slice)
open Paired (Spatial)
open Real
variable {r δ t : X → ℝ} {I : ∀ x, SingleCut.Instance (n x)}

namespace Grid.Source
open Clear.Writer
variable (h : Computes s (fun x => NCLWord.encode (I x))) (ord : ∀ x, Serial.Policy (I x))
  (M : ∀ x, Source (I x) (r x) (δ x))
  (a : Scalar s r) (c : Scalar s δ)
include h ord a c

open Attach

theorem row_mounted {i : ∀ x, A (I x)} (u : Computes s (fun x => code (i x)))
    (l : Scalar s (fun x => ((M x).file.rows (i x)).l))
    (b : Scalar s (fun x => ((M x).file.rows (i x)).u))
    (z : FrameData s (fun x => (M x).swing)) :
    Mounted.Read s (fun x => (M x).rowMark (i x)) ∧
      PhaseData s (fun x => (M x).rowAngle (i x)) := by
  have k := Clear.Writer.row h ord (fun x => (M x).S) a (i:=i) u
  have p := dialL h a (i:=i) u
  have h₁ := Development.Address.row_size h ord (i:=i) u
  have h₃ := Count.add h₁ (Count.const s 1)
  have h₂ := row_array h ord M a c (i:=i) u l b
  exact ⟨leaf_read (m:=fun x => rowTurns (i x))
    (u:=fun x => ((M x).rowsAt (i x)).corners)
    .left (fun x => Mount.good (rows (I x)) (M x).S .left
      (orderL (I x) (i x)).isLt) k (fun x => ((M x).on_row (i x)).order)
    h₃ h₂ z p,
    blade_phase .left k p⟩

theorem col_mounted {i : ∀ x, B (I x)} (u : Computes s (fun x => code (i x)))
    (l : Scalar s (fun x => ((M x).file.cols (i x)).l))
    (b : Scalar s (fun x => ((M x).file.cols (i x)).u)) :
    Mounted.Read s (fun x => (M x).colMark (i x)) ∧
      PhaseData s (fun x => (M x).colAngle (i x)) := by
  have k := Clear.Writer.col h (fun x => (M x).T) a (j:=i) u
  have p := dialR h ord a (j:=i) u
  have h₁ := Development.Address.col_size h ord (i:=i) u
  have h₃ := Count.add h₁ (Count.const s 1)
  have h₂ := col_array h ord M a c (i:=i) u l b
  exact ⟨leaf_read (m:=fun x => colTurns (i x))
    (u:=fun x => ((M x).colsAt (i x)).corners)
    .right (fun x => Mount.good (cols (I x)) (M x).T .right
      (orderR (I x) (i x)).isLt) k (fun x => ((M x).on_col (i x)).order)
    h₃ h₂ (FrameData.identity s) p,
    blade_phase .right k p⟩

#print axioms row_mounted
#print axioms col_mounted
end Grid.Source
end TriangleTree.Book.Jacket
