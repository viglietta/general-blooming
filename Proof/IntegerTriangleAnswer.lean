import IntegerTriangleHardComplete
import GridIndexedGeometry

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

open TriangleTree.Book.Jacket.Repaired
open TriangleTree.Book.Jacket.Repaired.Short.Writer
open FiniteDrawing.Compile.Serial (Computes)

theorem constructed : Upstream := by
  have h : Computes request (fun i : NCLWord.Input => NCLWord.encode i.2) := Computes.source _
  obtain ⟨q,e,l,r,t⟩ := NumericInput.models (I:=fun i : NCLWord.Input => i.2) h
  let v := fun i : NCLWord.Input =>
    (⟨i.1,i.2,enumeration _,q i,e i,l i,r i⟩ : TriangleTree.Book.Jacket.Repaired.Short.Writer.Source)
  have a : SourceQ request v := ⟨h,fun i => Serial.ordered i.2,fun _ => rfl⟩
  have b := a.source t.vertices t.accuracy t.left t.right
  have u (i) := (v i).correct (t.valid i)
  exact ⟨fun i => (v i).vertex,fun i => (v i).direction,a.table b,
    fun i => (u i).1,fun i => (u i).2.1,fun i => (u i).2.2⟩

theorem integer_coordinate_reduction :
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
        (L w ↔ ∃ M : Motion (solid f) r, b = true → M.Strict) :=
  complete constructed

theorem integer_pspace_complete (r : ContactPolicy) (b : Bool) :
    TapeSpace.InPSPACE (language r b) ∧
    ∀ A, TapeSpace.InPSPACE A → PolyRed A (language r b) :=
  pspace_complete constructed r b

theorem hard_for_valid_drawings (r : ContactPolicy) (b : Bool) (L : Language)
    (h : ∀ f, Shape f → (L (code f) ↔ ∃ M : Motion (solid f) r, b = true → M.Strict)) :
    ∀ A, TapeSpace.InPSPACE A → PolyRed A L :=
  hard_on_valid constructed r b L h

#print axioms integer_coordinate_reduction
#print axioms integer_pspace_complete
#print axioms hard_for_valid_drawings
end ContinuousBlooming.Drawings.Integer.Triangles
end
