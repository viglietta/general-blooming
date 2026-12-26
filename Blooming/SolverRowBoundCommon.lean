import SolverRowBoundWriter
import SolverPairedReduction

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Complexity ConvexUnfolding SaddleShell SaddleShell.DividerMotion FiniteDrawing
open FiniteDrawing.Compile.Serial (Computes)
open SectionF.RegisteredListFold (encodeList)
open scoped Classical
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 512

namespace RowBound
open Bridge
open ContinuousBlooming.Bounded (Unshared unshared)

theorem Small.common (H : Small) (A : Language) (h : TapeSpace.InPSPACE A) :
    ∃ u : Word → Word, PolyTime u ∧
    ∀ w, ∃ (i : SourceInput) (B : Model i.2) (f : Binary.File),
      Physical.Drawing.decodeFile (u w) = some f ∧ Presented B (decodeRows f) ∧
      Certificate B (decodeRows f) ∧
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
      (∀ r s, A w ↔ Occurrence.Affine.onWord r s (u w)) := by
  obtain ⟨Z,W,z⟩ := H
  obtain ⟨u,t,m⟩ := W.machine
  obtain ⟨i,p,ok⟩ := TwoRows.signed_hard A h
  refine ⟨fun w => u (source (i w)),polyTime_comp (g:=u) t p,fun w => ?_⟩
  let B := model Z (i w)
  obtain ⟨f,d,e⟩ := m (i w)
  have a : Certificate B (decodeRows f) := e.symm ▸ z (i w)
  have b : B.Faithful := (model_spec Z (i w)).2.2.1
  have c : Correct (i w) (u (source (i w))) := ⟨B,f,d,a.presented,b⟩
  refine ⟨i w,B,f,d,a.presented,a,a.rows,B.shape,unshared B,B.canonical,B.geometry.twelve,?_,
    ⟨B.trial⟩,fun y => b ((ok w).mp y),?_,?_,?_⟩
  · exact (a.presented.size rfl).trans_le B.size_bound
  · exact fun no => B.forced (mt (ok w).mpr no)
  · exact fun rule => (ok w).trans
      (((B.iff b rule).symm).trans (B.canonical_iff rule))
  · exact fun r s => (ok w).trans (c.policies r s)

#print axioms Small.common
end RowBound
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
