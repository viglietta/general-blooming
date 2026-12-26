import SolverSmallShared
import SolverSmallScales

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

def Reindexed {ι : Type} (p : ι → J → Point) (d : ℝ) :=
  ∀ i j (a b : J → J), Certified (p i ∘ a) (p j ∘ b) d

theorem subfaces (L : Listed s A) {p : ∀ x, A x → J → Point}
    (a : ReadPoints (A:=A) s p) :
    ∃ t : X → ℝ, Scalar s t ∧ ∀ x, 0 < t x ∧ Reindexed (p x) (t x) := by
  let P := fun (v : (J → J) × (J → J)) x d =>
    ∀ i j, Certified (p x i ∘ v.1) (p x j ∘ v.2) d
  have h (v : (J → J) × (J → J)) : ∃ t : X → ℝ, Scalar s t ∧
      ∀ x, 0 < t x ∧ P v x (t x) :=
    shared L (p:=fun x i => p x i ∘ v.1) (q:=fun x i => p x i ∘ v.2)
      (fun j => a (v.1 j)) (fun j => a (v.2 j))
  have k : ∀ v x d e, 0 < d → d ≤ e → P v x e → P v x d := by
    intro v x d e _ m f i j r u w y z
    exact m.trans (f i j r u w y z)
  obtain ⟨t,g,w⟩ := finiteScales (s:=s) (P:=P) univ k h
  exact ⟨t,g,fun x => ⟨(w x).1,fun i j u v =>
    (w x).2 (u,v) (mem_univ _) i j⟩⟩

#print axioms subfaces

end TriangleTree.SmallTest
