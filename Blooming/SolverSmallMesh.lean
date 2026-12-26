import SolverSmallReplace

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

open Complexity FreeNet.Distributed.Twelve.ShellScale.Code
variable {X : Type} {s : X → Word}
open Set Filter Topology
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open FiniteDrawing.Compile.Serial (Computes)
open Serial (Layout Listed list labels)
variable {A : X → Type} [∀ x, Layout (A x)] [∀ x, SerialTag (A x)]

open SaddleShell (Point)
set_option synthInstance.maxSize 512
variable {J : Type} [Fintype J]

variable {V : X → Type} [∀ x, Fintype (V x)]

theorem mesh_scale (L : Listed s A) {p : ∀ x, V x → Point} {f : ∀ x, A x → J → V x}
    (a : ReadPoints (A:=A) s (fun x i => p x ∘ f x i)) :
    ∃ t : X → ℝ, Scalar s t ∧ ∀ x, 0 < t x ∧
      ((∃ e > 0, Deform.Gap (complex (f x)) (p x) e) →
        Deform.Gap (complex (f x)) (p x) (t x)) := by
  obtain ⟨t,r,g⟩ := subfaces L (p:=fun x i => p x ∘ f x i) a
  exact ⟨t,r,fun x => ⟨(g x).1, replace_gap (f:=f x) (p:=p x) (g x).2⟩⟩

theorem effective (L : Listed s A) {p : ∀ x, V x → Point} {f : ∀ x, A x → J → V x}
    (a : ReadPoints (A:=A) s (fun x i => p x ∘ f x i))
    (b : ∀ x, ∃ e > 0, Deform.Gap (complex (f x)) (p x) e) :
    ∃ t : X → ℝ, Scalar s t ∧ ∀ x, 0 < t x ∧ Deform.Gap (complex (f x)) (p x) (t x) := by
  obtain ⟨t,r,g⟩ := mesh_scale L (p:=p) (f:=f) a
  exact ⟨t,r,fun x => ⟨(g x).1,(g x).2 (b x)⟩⟩

#print axioms mesh_scale
#print axioms effective

end TriangleTree.SmallTest
