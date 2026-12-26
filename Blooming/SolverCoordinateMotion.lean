import SolverCoordinateFinal

noncomputable section
namespace ContinuousBlooming.Drawings
open FreeNet FiniteDrawing SaddleShell Complexity Bridge

def blooms (r : ContactPolicy) (strict : Bool) : Language :=
  fun w => ∃ f : Binary.File, Physical.Drawing.decodeFile w = some f ∧
    ∃ M : Motion (Binary.data f) r, strict = true → M.Strict

theorem blooms_iff (r : ContactPolicy) (strict : Bool) (w : Word) :
    blooms r strict w ↔ Occurrence.Affine.onWord r strict w := by
  rw [Occurrence.Affine.onWord_iff]
  unfold blooms
  apply exists_congr
  intro f
  exact and_congr (Physical.Drawing.decode_iff w f) Iff.rfl

theorem pspace_complete (r : ContactPolicy) (strict : Bool) :
    TapeSpace.InPSPACE (blooms r strict) ∧
    ∀ A, TapeSpace.InPSPACE A → PolyRed A (blooms r strict) := by
  rw [show blooms r strict = Occurrence.Affine.onWord r strict from
    funext fun w => propext (blooms_iff r strict w)]
  exact complete r strict

open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code (decodeRows)
open FreeNet.Distributed.Twelve.ShellScale.Code.Paired
open ContinuousBlooming.Bounded (Unshared)
open SaddleShell.DividerMotion
set_option synthInstance.maxSize 512
set_option maxHeartbeats 400000

theorem valid_outputs (A : Language) (h : TapeSpace.InPSPACE A) :
    ∃ u : Word → Word, PolyTime u ∧
    ∀ w, ∃ (f : Binary.File) (i : SourceInput) (B : Model i.2),
      Physical.Drawing.decodeFile (u w) = some f ∧
      RowBound.Certificate B (decodeRows f) ∧
      (∀ l ∈ f, l.length ≤ 12 ∧ l.Nodup ∧
        (l.map (fun j => (Binary.coords j).1)).Nodup ∧
        (l.map (fun j => (Binary.coords j).2)).Nodup) ∧
      B.Shape ∧ Unshared B ∧ (∀ d, (vertices (B.X.polygon d)).ncard ≤ 12) ∧
      Nonempty (B.data.Attempt first last) ∧
      (A w → B.X.ExactBloom) ∧
      (¬ A w → ∀ M : B.data.Attempt first last, M.collision) ∧
      ∀ r strict, A w ↔ blooms r strict (u w) := by
  obtain ⟨u,t,a⟩ := coordinate_reduction A h
  refine ⟨u,t,fun w => ?_⟩
  obtain ⟨i,B,f,file,_,rows,count,shape,clear,_,size,_,trial,yes,no,_,ok⟩ := a w
  exact ⟨f,i,B,file,rows,count,shape,clear,size,trial,yes,no,
    fun r b => (ok r b).trans (blooms_iff r b _).symm⟩

#print axioms pspace_complete
#print axioms valid_outputs
end ContinuousBlooming.Drawings
