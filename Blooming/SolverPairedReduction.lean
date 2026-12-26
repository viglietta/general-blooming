import SolverPairedCommon

noncomputable section
namespace FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open Complexity Bridge SaddleShell SaddleShell.DividerMotion FiniteDrawing
open ContinuousBlooming.Bounded (Unshared unshared)
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512

theorem Build.common (H : Build) (A : Language) (h : TapeSpace.InPSPACE A) :
    ∃ u : Word → Word, PolyTime u ∧
    ∀ w, ∃ (i : SourceInput) (B : Model i.2) (f : Binary.File),
      Physical.Drawing.decodeFile (u w) = some f ∧ Presented B (decodeRows f) ∧
      B.Shape ∧ Unshared B ∧ B.X.snapshot = B.staticInput ∧
      (∀ d, (vertices (B.X.polygon d)).ncard ≤ 12) ∧
      f.length ≤ 700 * (Source.Wire.wiring i.2).length + 30030 ∧
      Nonempty (B.data.Attempt first last) ∧
      (A w → B.X.ExactBloom) ∧
      (¬ A w → ∀ M : B.data.Attempt first last, M.collision) ∧
      (∀ rule, A w ↔ B.staticInput.data.Blooms rule) ∧
      (∀ r s, A w ↔ Occurrence.Affine.onWord r s (u w)) := by
  obtain ⟨u,t,k⟩ := H.print
  obtain ⟨i,p,ok⟩ := TwoRows.signed_hard A h
  refine ⟨fun w => u (source (i w)),polyTime_comp (g:=u) t p,fun w => ?_⟩
  obtain ⟨B,f,d,a,b⟩ := k (i w)
  refine ⟨i w,B,f,d,a,B.shape,unshared B,B.canonical,B.geometry.twelve,?_,
    ⟨B.trial⟩,fun y => b ((ok w).mp y),?_,?_,?_⟩
  · exact (a.size rfl).trans_le B.size_bound
  · exact fun no => B.forced (mt (ok w).mpr no)
  · exact fun rule => (ok w).trans
      (((B.iff b rule).symm).trans (B.canonical_iff rule))
  · exact fun r s => (ok w).trans ((k (i w)).policies r s)

theorem Build.hard (H : Build) (r : ContactPolicy) (s : Bool)
    (A : Language) (h : TapeSpace.InPSPACE A) :
    PolyRed A (Occurrence.Affine.onWord r s) := by
  obtain ⟨u,t,k⟩ := H.print
  obtain ⟨i,p,ok⟩ := TwoRows.signed_hard A h
  exact ⟨fun w => u (source (i w)),polyTime_comp (g:=u) t p,
    fun w => (ok w).trans ((k (i w)).policies r s)⟩

#print axioms Build.common
#print axioms Build.hard
end FreeNet.Distributed.Twelve.ShellScale.Code.Paired
