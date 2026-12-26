import SolverSmallContact
import SolverBookBridgeFinal
import SolverTreeEdges

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

open SaddleShell (Point)
open Book Book.Development Book.Development.Address Book.BridgeMotion
open Growth (Patch)
open Blade.Joint (Corner)
open FanSample.Deck (vertices)
open Deform (Gap)
variable {ι α : Type} {P : Patch ι α} {D : Reader.Diagram P}
    {p : α → Point} {f : ι → Face} {δ : ℝ}
    (b : Reader.Rows D p f)
set_option synthInstance.maxSize 512

def closedTriangle (a : Face) := convexHull ℝ (vertices a)

theorem landed (i : ι) :
    closedTriangle (Book.Development.Address.terminal b.linkage f i) = sheet (landing b) (P.corners i) := by
  unfold closedTriangle sheet
  apply congrArg (convexHull ℝ)
  rw [D.names]
  ext x
  constructor
  · have e (c : Corner) : c.get (Book.Development.Address.terminal b.linkage f i) ∈ landing b '' Set.range (D.id i) :=
      ⟨D.id i c,⟨c,rfl⟩,(b.developed i c).symm⟩
    rintro (rfl|rfl|rfl)
    · exact e .apex
    · exact e .lo
    exact e .hi
  rintro ⟨_,⟨c,rfl⟩,rfl⟩
  change (b.linkage.placed b.linkage.goal b.linkage.finish (D.home (D.id i c))).f
    (p (D.id i c)) ∈ _
  rw [← b.developed]
  cases c <;> simp [vertices,Corner.get]

variable [Fintype α]
theorem exact_intersection (l : 0 < δ) (g : Gap (Set.range P.corners) (landing b) δ)
    (i j : ι) :
    closedTriangle (Book.Development.Address.terminal b.linkage f i) ∩ closedTriangle (Book.Development.Address.terminal b.linkage f j) =
      sheet (landing b) (P.corners i ∩ P.corners j) := by
  rw [landed,landed]
  exact meet g l ⟨i,rfl⟩ ⟨j,rfl⟩

def physical (f : ι → Face) (i j : ι) :=
  i ≠ j ∧ Growth.edge (closedTriangle (f i)) (closedTriangle (f j))

theorem physical_iff (l : 0 < δ) (g : Gap (Set.range P.corners) (landing b) δ)
    (u : P.Unbranched) (i j : ι) :
    physical (Book.Development.Address.terminal b.linkage f) i j ↔ P.adj i j := by
  unfold physical
  rw [landed,landed,contact g l (Set.mem_range_self i) (Set.mem_range_self j)]
  exact (P.adjacency u).symm

#print axioms exact_intersection
#print axioms physical_iff

end TriangleTree.SmallTest
