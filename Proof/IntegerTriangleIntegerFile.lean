import IntegerTriangleFrameArchive
import IntegerTriangleFrameRational
import AxisRealized
noncomputable section
namespace TriangleTree.Book.Jacket.Repaired
open SaddleShell FiniteDrawing Set
open TriangleTree.SmallTest TriangleTree.SmallTest.Drawing
open Blade.Joint (starts)
open scoped Classical
set_option maxHeartbeats 510000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
open Growth Growth.Cover Output Casing
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open Comparisons Comparisons.Wing FanSample
open SaddleMount.ExplicitNormal (V)
open SaddleMount.EffectivePlane (lift)
open SaddleMount.TrianglePair.Approx
open TriangleTree.Blade.Joint (Corner)
open Development Development.Reader
open Attach.AxisChart
variable {k : ℕ} (I : SingleCut.Instance k)
open SaddleMount.ExplicitNormal SaddleMount.EffectivePlane
open Development.Address
open FreeNet.Distributed.Twelve.ShellScale.Code
open SaddleMount.EffectivePlane (lift)
open TriangleTree.Blade.Joint (Corner)
open ExplicitFile (realVec make Mesh common)
open ContinuousBlooming.Drawings

variable {Q : Points I} {n : Skin I → V}

theorem material_proper {ι α : Type} {P : Patch ι α} {D : Diagram P} {p : α → Point}
    {f : ι → Face} (h : Reader.Rows D p f) : ∀ i, 0 < Spine.size (f i) := h.proper

theorem mesh_exists {α : Type} [Fintype α] (U : Repaired.Frame)
    (f g : α → Face)
    (h : ∀ i v, ∃ x : V, lift x = U.f (Corner.get v (f i)))
    (j : ∀ i v, ∃ x : V, lift x = U.f (Corner.get v (g i)))
    (plane : ∀ i c, (U.f (Corner.get c (g i))).2.2 = 0)
    (u : ∀ i, 0 < Spine.size (f i)) (v : ∀ i, 0 < Spine.size (g i))
    (ep : Drawing.Endpoints (Output.data f g)) {answer : Prop}
    (ans : ∀ r s, ExplicitFile.feasible (Output.data f g) r s ↔ answer) :
    ∃ x y : α → Corner → V,
      U.encodes f x ∧ U.encodes g y ∧ Audited (Frame.pairedMesh x y) answer := by
  choose x a using h
  choose y b using j
  exact ⟨x,y,a,b,U.archive f g x y a b plane u v ep ans⟩

theorem printed_file (b : PresentedRows I Q)
    {Y W : ℝ} (m : Preserved I Q Y W) (a : ∀ i, (indexed I Q i (n i)).Valid Q)
    (ep : Drawing.Endpoints (Output.data (triangles I (locatedAt I Q)) (unrolled I b)))
    (ans : ∀ r s, ExplicitFile.feasible (Output.data (triangles I (locatedAt I Q))
      (unrolled I b)) r s ↔ I.canReverse) :
    ∃ x y : Skin I → Corner → V,
      (printed I).encodes (triangles I (locatedAt I Q)) x ∧
      (printed I).encodes (unrolled I b) y ∧ Audited (Frame.pairedMesh x y) I.canReverse := by
  exact mesh_exists (printed I) (triangles I (locatedAt I Q)) (unrolled I b)
    (printed_rational I m) (unrolled_rational I b m a) (unrolled_plane I b m)
    (@material_proper (Skin I) (Cut I) (repairedNet I) (disk I) (locatedAt I Q ∘ Casing.sew I)
      (triangles I (locatedAt I Q)) b) (unrolled_proper I b) ep ans

theorem realized_file (m : ∃ Y W : ℝ, 0 < Y ∧ 0 < W ∧ Preserved I Q Y W)
    (a : ∀ i, (indexed I Q i (n i)).Valid Q) (r : Realized I Q) :
    ∃ M : Mesh, M.length = 4 * Fintype.card (Tag I) + 4 ∧ Audited M I.canReverse := by
  obtain ⟨_,_,_,_,h⟩ := m
  obtain ⟨b,_,g,t⟩ := r
  obtain ⟨x,y,_,_,u⟩ := printed_file I b h a g t
  refine ⟨_,?_,u⟩
  rw [Frame.pairedMesh,List.length_ofFn,Cover.size]

theorem decoded_integer {p : Site I → Point} {ε : ℝ}
    (a : Prepared I (system I) p ε Q n) (r : Realized I Q) :
    ∃ M : Mesh, M.length = 4 * Fintype.card (Tag I) + 4 ∧ Audited M I.canReverse :=
  realized_file I a.2.1 a.2.2.2.2.1 r

#print axioms decoded_integer
end TriangleTree.Book.Jacket.Repaired
end

