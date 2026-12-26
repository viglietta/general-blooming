import WeldMembership
import IntegerValidated

noncomputable section
namespace Welded
open SaddleShell FiniteDrawing
open Complexity Bridge Bridge.TapeSpace
open ContinuousBlooming.Drawings.Integer
open ContinuousBlooming.Drawings.Integer.Triangles (solid)
open TriangleTree.Deform (BoundsBall)
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

theorem without_seams (f : File) :
    Gate.Legal .general f ↔ Valid f ∧ ∀ i j, ¬seam f i j := by
  constructor
  · intro h
    exact ⟨valid_of_legal h,fun i j a => h.faces.nonflat i j a.1 a.2⟩
  rintro ⟨h,a⟩
  refine ⟨h.listed,?_,h.closed,h.links,h.net⟩
  exact ⟨fun i => (h.cells i).1,fun i => (h.cells i).2.1,
    fun i => (h.cells i).2.2.1,fun i => (h.cells i).2.2.2,
    h.exactJoint,fun i j u p => a i j ⟨u,p⟩,h.developed⟩

theorem agree {f : File} (h : Gate.Legal .general f) (r : ContactPolicy) (b : Bool) :
    problem r b (code f) ↔ Gate.problem .general r b (code f) := by
  rw [decision,Gate.decision,possible_iff h,and_iff_right h,and_iff_right (valid_of_legal h)]

theorem common (m : Gate.Model) (L : Language) (h : InPSPACE L) :
    ∃ u : Word → Word, PolyTime u ∧ ∀ w, ∃ f : File,
      u w = code f ∧ Gate.Legal m f ∧ Valid f ∧ (∀ i j, ¬seam f i j) ∧
      BoundsBall (⋃ d, polygon (solid f) d) ∧
      ∀ r b, (L w ↔ problem r b (u w)) ∧ (L w ↔ Gate.problem m r b (u w)) := by
  obtain ⟨u,t,k⟩ := Gate.valid_outputs m L h
  refine ⟨u,t,fun w => ?_⟩
  obtain ⟨f,e,_,l,ball,j⟩ := k w
  obtain ⟨a,c⟩ := (without_seams f).mp l.general
  refine ⟨f,e,l,a,c,ball,fun r b => ⟨?_,(j r b).1⟩⟩
  rw [e,decision,and_iff_right a,possible_iff l.general]
  exact (j r b).2

theorem complete (r : ContactPolicy) (b : Bool) :
    InPSPACE (problem r b) ∧ ∀ L, InPSPACE L → PolyRed L (problem r b) := by
  refine ⟨upper r b,fun L h => ?_⟩
  obtain ⟨u,t,k⟩ := common .triangular L h
  refine ⟨u,t,fun w => ?_⟩
  obtain ⟨_,_,_,_,_,_,a⟩ := k w
  exact (a r b).1

#print axioms complete
end Welded
end
