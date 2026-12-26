import SolverRowBoundPanel
import SolverRowBoundCommon
import SolverAssembleReduction

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Complexity ConvexUnfolding SaddleShell SaddleShell.DividerMotion FiniteDrawing
open FiniteDrawing.Compile.Serial (Computes)
open SectionF.RegisteredListFold (encodeList)
open scoped Classical
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 512

namespace Enumeration
open Bridge
open ContinuousBlooming.Bounded (Unshared)

theorem small_order (o : Order) : RowBound.Small := small_platform (chosen_source o).platform

theorem common_rows (o : Order) (A : Language) (h : TapeSpace.InPSPACE A) :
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
  (small_order o).common A h

#print axioms common_rows
end Enumeration
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
