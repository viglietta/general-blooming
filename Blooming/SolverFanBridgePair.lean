import SolverFanBridgeSelected
import SolverSmallPhysical
import SolverBookReaderPlane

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

open Blade.Joint (Corner)
open Deform (Gap)
open Growth.Cover (hinges)
open Relation
variable {n : ℕ} {I : SingleCut.Instance n} {μ : ℝ}
    {C : Casing I μ} {M c d cap t ε : ℝ}
    {q : Casing.Site I → Point} {f g : Skin I → Face}

structure SoundPair {n : ℕ} (I : SingleCut.Instance n) (f g : Skin I → Face) : Prop where
  surface : Casing.CertifiedSurface (Output.data f g)
  developed : ∃ p : Casing.Site I → Point,
    ∃ b : Reader.Rows (chart I) (p ∘ Casing.sew I) f,
      clean b ∧ g = Book.Development.Address.terminal b.linkage f
  flat : ∃ n c, 0 < Spine.sq n ∧ ∀ i v, Spine.ip n (Corner.get v (g i)) = c
  folded : ∃ p : Casing.Site I → Point, ∀ i j, closedTriangle (f i) ∩ closedTriangle (f j) =
    sheet p (Casing.patches I i ∩ Casing.patches I j)
  spread : ∃ p : Casing.Cut I → Point, ∀ i j, closedTriangle (g i) ∩ closedTriangle (g j) =
    sheet p (Set.range (Casing.cutIDs I i) ∩ Set.range (Casing.cutIDs I j))
  axes : physical g = (hinges I).adj
  connected : ∀ i j, ReflTransGen (physical g) i j
  tree : ∀ h : ℕ → Skin I, (∀ i, physical g (h i) (h (i+1))) → ∃ i, h i = h (i+2)
  exact_answer : ∀ rule keep, ExplicitFile.feasible (Output.data f g) rule keep ↔ I.canReverse

theorem Selected.pair {R : Deform.Marks (Casing.Site I)}
    (w : Selected C R M c d cap t ε)
    (b : Reader.Rows (chart I) (R.position C.position t ε ∘ Casing.sew I) f)
    (a : C.Closed) (path : Route C M c d)
    (back : ∀ rule, Motion
      (Output.data f (Book.Development.Address.terminal b.linkage f)) rule → I.canReverse) :
    SoundPair I f (Book.Development.Address.terminal b.linkage f) := by
  obtain ⟨h,l,u⟩ := w.solution b a path back
  obtain ⟨x,y,z⟩ := physical_tree b l
  exact ⟨h,⟨_,b,l,rfl⟩,b.planar,
    ⟨_,folded_contact b (half_pos w.pos) w.folded⟩,
    ⟨_,cut_contact b l⟩,x,y,z,u⟩

#print axioms Selected.pair
end TriangleTree.SmallTest
