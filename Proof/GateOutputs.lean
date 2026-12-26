import GateTriGeo
import GateTriLinks
import GateRecords
import GateTwelve
import GateBoundBall
import GateVerification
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

theorem triangular_outputs (L : Language) (h : InPSPACE L) :
    ∃ u : Word → Word, PolyTime u ∧ ∀ w, ∃ (i : NCLWord.Input) (f : File),
      u w = code f ∧ Legal .triangular f ∧
      (∀ l ∈ f, l.length = 3) ∧
      f.length ≤ 2560 * (FreeNet.Source.Wire.wiring i.2).length + 108852 ∧
      BoundsBall (⋃ d, polygon (solid f) d) ∧
      (∀ d e, d ≠ e → ¬ PlanarFace (polygon (solid f) d ∪ polygon (solid f) e)) ∧
      (L w ↔ i.2.canReverse) ∧
      ∀ r b, L w ↔ ∃ M : Motion (solid f) r, b = true → M.Strict := by
  obtain ⟨u,p,x⟩ := Triangles.links_reduction.2 L h
  refine ⟨u,p,fun w => ?_⟩
  obtain ⟨i,f,c,_,_,z,_,k,_,sp,net,links,g,ball,flat,e,y⟩ := x w
  refine ⟨i,f,c,⟨triangleRows f ?_,(geo_of_endpoints g).surface,sp,links,net⟩,
    fun l a => (z l a).1,k,ball,flat,e,fun r b => (y r b).2⟩
  intro l hl
  obtain ⟨t,_,a,b,d⟩ := z l hl
  exact ⟨t,a,b,d⟩

theorem bounded_outputs (L : Language) (h : InPSPACE L) :
    ∃ u : Word → Word, PolyTime u ∧ ∀ w, ∃ (i : NCLWord.Input) (f : File),
      u w = code f ∧ Legal .bounded f ∧
      (∀ l ∈ f, 3 ≤ l.length ∧ l.length ≤ 12) ∧
      f.length ≤ 700 * (FreeNet.Source.Wire.wiring i.2).length + 30030 ∧
      BoundsBall (⋃ d, polygon (solid f) d) ∧
      (∀ d e, d ≠ e → (polygon (solid f) d ∩ polygon (solid f) e).Nonempty →
        ¬ PlanarFace (polygon (solid f) d ∪ polygon (solid f) e)) ∧
      (∀ d, ∀ p ∈ corners (solid f) d, degree (solid f) p = 3 ∨ degree (solid f) p = 4) ∧
      (∀ p, {d | p ∈ polygon (solid f) d}.ncard ≤ 4) ∧
      (L w ↔ i.2.canReverse) ∧
      ∀ r b, L w ↔ ∃ M : Motion (solid f) r, b = true → M.Strict := by
  obtain ⟨u,p,x⟩ := PairedInteger.Strip.Topology.validated_machine L h
  refine ⟨u,p,fun w => ?_⟩
  obtain ⟨i,f,c,d,g,e,y⟩ := x w
  exact ⟨i,f,c,g,d.shape.rows,d.size.trans (Bounded.linear_bound i.2),
    d.shape.ball,d.shape.nonflat,fun j => (g.listed j).2.2.2.2,d.shape.valence,e,y⟩

#print axioms triangular_outputs
#print axioms bounded_outputs
end ContinuousBlooming.Drawings.Integer.Gate
end
