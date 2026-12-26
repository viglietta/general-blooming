import GateOutputs
noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Gate
open Complexity Bridge Bridge.TapeSpace SaddleShell FiniteDrawing
open Triangles (solid)
open TriangleTree.Deform (BoundsBall)
open scoped Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

theorem valid_outputs (m : Model) (L : Language) (h : InPSPACE L) :
    ∃ u : Word → Word, PolyTime u ∧ ∀ w, ∃ f : File,
      u w = code f ∧ FreeNet.Physical.Drawing.decodeFile (u w) = some (embed f) ∧
      Legal m f ∧ BoundsBall (⋃ d, polygon (solid f) d) ∧
      ∀ r b, (L w ↔ problem m r b (u w)) ∧
        (L w ↔ ∃ M : Motion (solid f) r, b = true → M.Strict) := by
  have k : ∃ u : Word → Word, PolyTime u ∧ ∀ w, ∃ f : File,
      u w = code f ∧ Legal m f ∧ BoundsBall (⋃ d, polygon (solid f) d) ∧
      ∀ r b, L w ↔ ∃ M : Motion (solid f) r, b = true → M.Strict := by
    cases m with
    | bounded =>
      obtain ⟨u,p,t⟩ := bounded_outputs L h
      refine ⟨u,p,fun w => ?_⟩
      obtain ⟨_,f,c,g,_,_,ball,_,_,_,_,e⟩ := t w
      exact ⟨f,c,g,ball,e⟩
    | general | triangular =>
      obtain ⟨u,p,t⟩ := triangular_outputs L h
      refine ⟨u,p,fun w => ?_⟩
      obtain ⟨_,f,c,g,_,_,ball,_,_,e⟩ := t w
      exact ⟨f,c,by first | exact g | exact g.general,ball,e⟩
  obtain ⟨u,p,t⟩ := k
  refine ⟨u,p,fun w => ?_⟩
  obtain ⟨f,c,g,a,e⟩ := t w
  refine ⟨f,c,(FreeNet.Physical.Drawing.decode_iff _ _).mpr c.symm,g,a,fun r b => ⟨?_,e r b⟩⟩
  rw [c,decision,and_iff_right g]
  exact e r b

theorem pspace_complete (m : Model) (r : ContactPolicy) (b : Bool) :
    InPSPACE (problem m r b) ∧ ∀ L, InPSPACE L → PolyRed L (problem m r b) := by
  refine ⟨upper m r b,fun L h => ?_⟩
  obtain ⟨u,p,t⟩ := valid_outputs m L h
  refine ⟨u,p,fun w => ?_⟩
  obtain ⟨_,_,_,_,_,e⟩ := t w
  exact (e r b).1

#print axioms valid_outputs
#print axioms pspace_complete
end ContinuousBlooming.Drawings.Integer.Gate
end
