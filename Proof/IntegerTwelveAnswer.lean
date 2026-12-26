import StripArchiveSupply
import DividerAssembly

noncomputable section
namespace ContinuousBlooming.Drawings.Integer.Bounded
open Complexity Bridge FiniteDrawing SaddleShell
open FreeNet.Distributed FreeNet.Distributed.Twelve
open PairedInteger.Strip.Topology
open ContinuousBlooming.Drawings.Integer.Triangles (solid)
open scoped Classical
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512
set_option maxRecDepth 4096

theorem linear_bound {n : ℕ} (I : SingleCut.Instance n) :
    14 * (1 + 2*groups I + Fintype.card (Blade I)) ≤ 700 * (FreeNet.Source.Wire.wiring I).length + 30030 := by
  have g : groups I = 5 * FreeNet.Distributed.Twelve.size I + 16 := rfl
  have b := blades I
  have s := FreeNet.Distributed.Twelve.linear I
  omega

theorem integer_coordinate_reduction :
    (∀ r b, TapeSpace.InPSPACE (language r b)) ∧
    ∀ L, TapeSpace.InPSPACE L →
    ∃ u : Word → Word, PolyTime u ∧
    ∀ w, ∃ (i : NCLWord.Input) (f : File),
      u w = code f ∧ (check (u w)).headD false = true ∧
      FreeNet.Physical.Drawing.decodeFile (u w) = some (embed f) ∧
      (∀ c ∈ f, 3 ≤ c.length ∧ c.length ≤ 12 ∧ PairedInteger.Strip.Topology.Unique c ∧ ∀ v ∈ c, v.2.2.2 = 0) ∧
      f.length ≤ 14 * (1 + 2*groups i.2 + Fintype.card (Blade i.2)) ∧
      f.length ≤ 700 * (FreeNet.Source.Wire.wiring i.2).length + 30030 ∧
      Certified f ∧ Corners f ∧
      (∀ d e, d ≠ e → (polygon (solid f) d ∩ polygon (solid f) e).Nonempty →
        ¬ PlanarFace (polygon (solid f) d ∪ polygon (solid f) e)) ∧
      (∀ p, {d | p ∈ polygon (solid f) d}.ncard ≤ 4) ∧ (L w ↔ i.2.canReverse) ∧
      ∀ r b, (L w ↔ language r b (u w)) ∧
        (L w ↔ ∃ M : Motion (solid f) r, b = true → M.Strict) := by
  refine ⟨membership,fun L h => ?_⟩
  obtain ⟨u,p,a⟩ := machine supplied L h
  refine ⟨u,p,fun w => ?_⟩
  obtain ⟨i,f,c,b,d,z,n,g,t,e,m⟩ := a w
  exact ⟨i,f,c,b,d,z,n,n.trans (linear_bound i.2),g,t,g.nonflat,g.valence,e,m⟩

theorem hard_for_valid_drawings (r : ContactPolicy) (b : Bool) (L : Language)
    (h : ∀ f, Certified f → (L (code f) ↔ ∃ M : Motion (solid f) r, b = true → M.Strict)) :
    ∀ A, TapeSpace.InPSPACE A → PolyRed A L :=
  hard_on_valid supplied r b L h

theorem integer_pspace_complete (r : ContactPolicy) (b : Bool) :
    TapeSpace.InPSPACE (language r b) ∧
    ∀ A, TapeSpace.InPSPACE A → PolyRed A (language r b) :=
  ⟨membership r b,hard_for_valid_drawings r b _ (fun f _ => Triangles.read_code f r b)⟩

#print axioms integer_coordinate_reduction
#print axioms integer_pspace_complete
#print axioms hard_for_valid_drawings
end ContinuousBlooming.Drawings.Integer.Bounded
end
