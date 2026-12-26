import IntegerTriangleHardCensus

noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Triangles
open TriangleTree TriangleTree.SmallTest
open FiniteDrawing SaddleShell Complexity Bridge
open FreeNet.Distributed.Twelve.ShellScale.Code
open scoped Classical
set_option maxHeartbeats 380000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
open TriangleTree.Comparisons

theorem complete (t : Upstream) :
    (∀ r b, TapeSpace.InPSPACE (language r b)) ∧
    ∀ L, TapeSpace.InPSPACE L → ∃ u : Word → Word, PolyTime u ∧
    ∀ w, ∃ (i : NCLWord.Input) (f : File),
      u w = code f ∧ (check (u w)).headD false = true ∧
      FreeNet.Physical.Drawing.decodeFile (u w) = some (embed f) ∧
      (∀ l ∈ f, l.length = 3 ∧ l.Nodup ∧ (l.map Prod.fst).Nodup ∧ (l.map Prod.snd).Nodup) ∧
      f.length = 16 * contacts i.2 + 8 * (Fintype.card (A i.2) + Fintype.card (B i.2)) + 20 ∧
      f.length ≤ 2560 * (FreeNet.Source.Wire.wiring i.2).length + 108852 ∧
      Shape f ∧ Drawing.Endpoints (solid f) ∧ Deform.BoundsBall (⋃ d, polygon (solid f) d) ∧
      (∀ d e, d ≠ e → ¬ PlanarFace (polygon (solid f) d ∪ polygon (solid f) e)) ∧
      (L w ↔ i.2.canReverse) ∧
      ∀ r b, (L w ↔ language r b (u w)) ∧
        (L w ↔ ∃ M : Motion (solid f) r, b = true → M.Strict) := by
  refine ⟨membership,fun L h => ?_⟩
  obtain ⟨u,p,a⟩ := valid_outputs t L h
  refine ⟨u,p,fun w => ?_⟩
  obtain ⟨i,f,c,b,d,z,g,e,m⟩ := a w
  exact ⟨i,f,c,b,d,g.rows,z.trans (exact_count i.2),z.trans_le (linear_bound i.2),
    g,g.endpoints,g.ball,g.different,e,m⟩

theorem hard_on_valid (t : Upstream) (r : ContactPolicy) (b : Bool) (L : Language)
    (h : ∀ f, Shape f → (L (code f) ↔ ∃ M : Motion (solid f) r, b = true → M.Strict)) :
    ∀ A, TapeSpace.InPSPACE A → PolyRed A L := by
  intro A ha
  obtain ⟨u,p,k⟩ := valid_outputs t A ha
  refine ⟨u,p,fun w => ?_⟩
  obtain ⟨_,f,c,_,_,_,g,_,m⟩ := k w
  rw [c]
  exact (m r b).2.trans (h f g).symm

#print axioms complete
#print axioms hard_on_valid
end ContinuousBlooming.Drawings.Integer.Triangles
end
