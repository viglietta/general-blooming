import SolverFanBridgeWriter
import SolverFanJointMeasure
import SolverBookFrontMachine

noncomputable section
namespace TriangleTree.SmallTest
open scoped Classical
open Complexity FreeNet.Distributed.Twelve.ShellScale.Code
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FiniteDrawing.Compile.Serial (Computes)
open SaddleShell (Point ContactPolicy Placement)
open Book Book.Jacket Book.Development Book.Development.Address Book.BridgeMotion
open Growth.Cover (Skin net)
open Bridge FiniteDrawing
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 260000

theorem SoundPair.proper {n : ℕ} {I : SingleCut.Instance n}
    {f g : Skin I → Face} (p : SoundPair I f g) (i : Skin I) :
    0 < Spine.size (f i) ∧ 0 < Spine.size (g i) := by
  obtain ⟨_,b,_,rfl⟩ := p.developed
  have l := Blade.Joint.same_lengths (P:=b.linkage.placed b.linkage.goal b.linkage.finish i)
    (b:=f i) rfl
  refine ⟨b.proper i,?_⟩
  rw [Book.Development.Address.terminal,l.size_eq]
  exact b.proper i

open Output (data triangular)

def Presentation {n : ℕ} (I : SingleCut.Instance n) (w : Word) :=
  ∃ p, Physical.Drawing.decodeFile w = some p ∧ triangular p ∧
    ∃ f g, SoundPair I f g ∧
      Nonempty (Same (Paired.contents (decodeRows p)) (data f g))

variable {X : Type} {s : X → Word} {n : X → ℕ}
    {I : ∀ x, SingleCut.Instance (n x)}

theorem Writable.machine (p : Writable s I) :
    ∃ u : Word → Word, PolyTime u ∧ ∀ x, Presentation (I x) (u (s x)) ∧
      ∀ r : ContactPolicy, ∀ b : Bool, Occurrence.Affine.onWord r b (u (s x)) ↔
        (I x).canReverse := by
  obtain ⟨f,g,⟨W⟩,j⟩ := p
  obtain ⟨u,h,t⟩ := W.triangles (fun x i => ((j x).proper i).1)
    (fun x i => ((j x).proper i).2)
  refine ⟨u,h,fun x => ?_⟩
  obtain ⟨k,a,b,c,d⟩ := t x
  exact ⟨⟨k,a,c,f x,g x,j x,b⟩,fun r v => (d r v).trans ((j x).exact_answer r v)⟩

#print axioms Writable.machine
end TriangleTree.SmallTest
