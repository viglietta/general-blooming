import SolverFanValenceSurface
import SolverSmallChosen
import SolverSmallRoute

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

namespace Selected
variable {n : ℕ} {I : SingleCut.Instance n} {μ : ℝ}
    {C : Casing I μ} {M c d cap t ε : ℝ} {R : Deform.Marks (Casing.Site I)}
    (w : Selected C R M c d cap t ε)

include w in
theorem rows :
    Reader.Rows (chart I) (R.position C.position t ε ∘ Casing.sew I)
      (Casing.initial I (R.position C.position t ε)) :=
  Casing.rows_of_general I R w.general

variable {f : Skin I → Face}
    (b : Reader.Rows (chart I) (R.position C.position t ε ∘ Casing.sew I) f)
include b w

theorem surface (g : Skin I → Face) : Casing.CertifiedSurface (Output.data f g) :=
  Casing.certified R w.general w.ball (half_pos w.pos) w.folded b.reads g

theorem solution (a : C.Closed) (path : Route C M c d)
    (back : ∀ rule, Motion
      (Output.data f (Book.Development.Address.terminal b.linkage f)) rule → I.canReverse) :
    let D := Output.data f (Book.Development.Address.terminal b.linkage f)
    Casing.CertifiedSurface D ∧ clean b ∧
      ∀ rule keep, ExplicitFile.feasible D rule keep ↔ I.canReverse := by
  obtain ⟨A,D,B,v,z,k⟩ := w.works
  exact ⟨w.surface b _,route_correct b a path z k back⟩

#print axioms rows
#print axioms solution
end Selected
end TriangleTree.SmallTest
