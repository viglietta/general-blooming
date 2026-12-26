import SolverSmallArcTiles
import SolverSampleShellInner

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

namespace SweepTest
open SaddleShell (Point)
variable {J ι : Type}

open Complexity FreeNet.Distributed.Twelve.ShellScale.Code
open SaddleKin (V)
open Book.Attach.Backbone (direction)
variable {X : Type} {s : X → Word}
set_option synthInstance.maxSize 512

open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FiniteDrawing.Compile.Serial (Computes)
open Serial (Layout Listed labels)

open SaddleShell (Placement)

open SaddleKin (Side)
open TriangleTree.Blade.Joint (Corner)
open FanSample

open Set
open FanSample.Deck (vertices weights_of_hull)
open SaddleKin (coords point)

open Book.Jacket (Mounted)
open Book.Jacket.Fill (Mesh)
open Filter Topology
set_option maxHeartbeats 350000

abbrev ThreeIds (A : Type) := A × A × A

def triangle (p : ι → Point) (i : ThreeIds ι) :=
  nodes ⟨p i.1,p i.2.1,p i.2.2⟩

theorem from_tiles {n : ℕ} (v : Fin (n+1) → Point)
    (D : Mesh ι n) (e : region v = Book.Jacket.Fill.union (D.face v)) :
    Covers (region v) (triangle v) := by
  intro p h
  rw [e] at h
  obtain ⟨i,k⟩ := Set.mem_iUnion.mp h
  let idx := Book.Jacket.Fill.index n
  refine ⟨(idx (D.tile i).a,idx (D.tile i).b,idx (D.tile i).c),?_⟩
  change p ∈ region (nodes (D.face v i)) ∧ region (nodes (D.face v i)) ⊆ _
  rw [region_nodes,e]
  exact ⟨k,Set.subset_iUnion (fun j => convexHull ℝ (vertices (D.face v j))) i⟩

theorem mounted_tiles {n : ℕ} (M : Mounted n) :
    M.sheet = Book.Jacket.Fill.union ((Book.Jacket.Fill.rays M.large).face M.vertex) := by
  have h := M.shape.fits.filter_mono (nhdsWithin_le_nhds (s:=Ioi 0))
  obtain ⟨μ,u,v⟩ := (h.and self_mem_nhdsWithin).exists
  have t : 0 < μ := v
  have z : Book.Jacket.Polygon.Bounded μ (fun _ : Fin (n+1) => 0) := by
    intro _
    rw [abs_zero]
    positivity
  rw [← M.front_eq (x:=u t) (h:=z)]
  exact M.tiled _

theorem board {n : ℕ} (M : Mounted n) (E : SaddleShell.Placement)
    (v : Fin (n+1) → Point) (e : ∀ i, M.vertex i = E.f (v i)) :
    Covers (region v) (triangle v) := by
  let D := Book.Jacket.Fill.rays M.large
  apply from_tiles v D
  apply (Book.Jacket.Grid.blend E).reflect (V:=region v) D v (convex_convexHull ℝ (Set.range v))
    (fun i => subset_convexHull ℝ (Set.range v) ⟨i,rfl⟩) E.injective.injOn
  rw [show E.f ∘ v = M.vertex from (funext e).symm,← mounted_tiles,region,
    ← Book.Jacket.Grid.sheet_image M E v e]

#print axioms board

end SweepTest
end TriangleTree.SmallTest
