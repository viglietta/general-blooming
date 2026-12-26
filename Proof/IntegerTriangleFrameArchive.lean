import IntegerTriangleFrameMesh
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
open FreeNet.Distributed.Twelve.ShellScale.Code
open SaddleMount.EffectivePlane (lift)
open TriangleTree.Blade.Joint (Corner)
open ExplicitFile (realVec make Mesh common)
open ContinuousBlooming.Drawings

def Audited (M : Mesh) (answer : Prop) :=
    let p := make M
    let w := Integer.code (Integer.ofMesh M)
    FreeNet.Physical.Drawing.decodeFile w = some p ∧
    Output.triangular p ∧
    Drawing.Endpoints (Paired.contents (decodeRows p)) ∧
    (∀ r s, Integer.language r s w ↔ answer) ∧
    (∀ r s, ExplicitFile.feasible (Paired.contents (decodeRows p)) r s ↔ answer)

namespace Frame
variable {α : Type} [Fintype α] (U : Frame) (f g : α → Face)

theorem archive (x y : α → Corner → ExplicitFile.Triple)
    (a : U.encodes f x) (b : U.encodes g y)
    (plane : ∀ i c, (U.f (Corner.get c (g i))).2.2 = 0)
    (u : ∀ i, 0 < Spine.size (f i)) (v : ∀ i, 0 < Spine.size (g i))
    (ep : Drawing.Endpoints (Output.data f g)) {answer : Prop}
    (ans : ∀ r s, ExplicitFile.feasible (Output.data f g) r s ↔ answer) :
    Audited (pairedMesh x y) answer := by
  let M := pairedMesh x y
  let V := U.enlarged M
  let p := make M
  have d : decodeRows p = V.matrix f g := U.decoding f g x y a b
  obtain ⟨t⟩ := V.reindexed f g _ d
  have z : ∀ i, ∀ q ∈ stops (Output.data f g) i, (V.f q).2.2 = 0 := by
    rintro i _ ⟨w,h,rfl⟩
    obtain ⟨c,rfl⟩ := (Drawing.record _ _).mp h
    change (common M:ℝ) * (U.f (Corner.get c (g i))).2.2 = 0
    rw [plane,mul_zero]
  have e (r s) : ExplicitFile.feasible (Paired.contents (decodeRows p)) r s ↔ answer :=
    t.equivalent.trans ((V.equivalent _ r s).trans (ans r s))
  refine ⟨?_,V.allThree f g p d u v,reindexEndpoints t (V.endpoints _ ep z),
    fun r s => (raw M r s).trans (e r s),e⟩
  rw [Integer.code_ofMesh]
  exact (ExplicitFile.writer M).2.1

end Frame
#print axioms Frame.archive
end TriangleTree.Book.Jacket.Repaired
end
