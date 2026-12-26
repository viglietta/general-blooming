import SolverRowBoundFinal
import SolverTriangularSerialOrdered

noncomputable section
namespace ContinuousBlooming.Drawings
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code
open FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Complexity Bridge SaddleShell SaddleShell.DividerMotion FiniteDrawing
open ContinuousBlooming.Bounded (Unshared)
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512

theorem writer : ShellScale.Code.Paired.Build := ShellScale.Code.Paired.Enumeration.from_order (fun i => ShellScale.Code.Serial.ordered i.2)

theorem coordinate_reduction (A : Language) (h : TapeSpace.InPSPACE A) :
    ∃ u : Word → Word, PolyTime u ∧
    ∀ w, ∃ (i : SourceInput) (B : Model i.2) (f : Binary.File),
      Physical.Drawing.decodeFile (u w) = some f ∧ Presented B (decodeRows f) ∧
      RowBound.Certificate B (decodeRows f) ∧
      (∀ l ∈ f, l.length ≤ 12 ∧ l.Nodup ∧
        (l.map (fun j => (Binary.coords j).1)).Nodup ∧
        (l.map (fun j => (Binary.coords j).2)).Nodup) ∧
      B.Shape ∧ Unshared B ∧ B.X.snapshot = B.staticInput ∧
      (∀ d, (vertices (B.X.polygon d)).ncard ≤ 12) ∧
      f.length ≤ 700 * (Source.Wire.wiring i.2).length + 30030 ∧
      Nonempty (B.data.Attempt first last) ∧
      (A w → B.X.ExactBloom) ∧
      (¬ A w → ∀ M : B.data.Attempt first last, M.collision) ∧
      (∀ rule, A w ↔ B.staticInput.data.Blooms rule) ∧
      (∀ r s, A w ↔ Occurrence.Affine.onWord r s (u w)) :=
  ShellScale.Code.Paired.Enumeration.common_rows (fun i => ShellScale.Code.Serial.ordered i.2) A h

theorem complete (r : ContactPolicy) (b : Bool) :
    TapeSpace.InPSPACE (Occurrence.Affine.onWord r b) ∧
    ∀ A, TapeSpace.InPSPACE A → PolyRed A (Occurrence.Affine.onWord r b) :=
  writer.complete r b

theorem three :
    ShellScale.Code.Paired.Complete (Binary.language .openFaces) ∧
    ShellScale.Code.Paired.Complete (Binary.language .original) ∧
    ShellScale.Code.Paired.Complete (Occurrence.Affine.onWord .original true) := writer.three

#print axioms coordinate_reduction
#print axioms complete
#print axioms three
end ContinuousBlooming.Drawings
