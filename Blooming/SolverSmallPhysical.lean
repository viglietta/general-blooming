import SolverSmallFlat
import SolverSmallRoute
import SolverFanValenceTree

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

open SaddleShell (Point ContactPolicy Placement)
open Book Book.Jacket Book.Development Book.Development.Address Book.BridgeMotion
open Growth.Cover (Skin net)
open Bridge FiniteDrawing
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
variable {n : ℕ} {I : SingleCut.Instance n} {μ : ℝ}
    {C : Casing I μ} {M c d : ℝ}

open Growth.Cover (hinges)
open Deform (Gap)
open Relation

variable {q : Casing.Site I → Point} {f : Skin I → Face}
    (b : Reader.Rows (chart I) (q ∘ Casing.sew I) f)

theorem physical_tree (k : clean b) :
    let T := physical (Book.Development.Address.terminal b.linkage f)
    T = (hinges I).adj ∧
    (∀ i j, ReflTransGen T i j) ∧
    (∀ h : ℕ → Skin I, (∀ i, T (h i) (h (i+1))) → ∃ i, h i = h (i+2)) := by
  obtain ⟨d,l,g⟩ := k
  have e : physical (Book.Development.Address.terminal b.linkage f) = (hinges I).adj :=
    funext fun i => funext fun j => propext (physical_iff b l g (Growth.Valence.no_third I) i j)
  dsimp only
  rw [e]
  exact ⟨rfl,Growth.Cover.spanning I⟩

theorem cut_contact (k : clean b) (i j : Skin I) :
    closedTriangle (Book.Development.Address.terminal b.linkage f i) ∩
      closedTriangle (Book.Development.Address.terminal b.linkage f j) =
    sheet (landing b) (Set.range (Casing.cutIDs I i) ∩ Set.range (Casing.cutIDs I j)) := by
  obtain ⟨d,l,g⟩ := k
  rw [← Growth.Cover.actual I i,← Growth.Cover.actual I j]
  exact exact_intersection b l g i j

include b in
theorem folded_contact {d : ℝ} (l : 0 < d) (g : Gap (Casing.complex I) q d)
    (i j : Skin I) : closedTriangle (f i) ∩ closedTriangle (f j) =
      sheet q (Casing.patches I i ∩ Casing.patches I j) := by
  have n (x : Skin I) : closedTriangle (f x) = sheet q (Casing.patches I x) := by
    unfold closedTriangle sheet
    rw [b.named,Casing.patch_sew,Set.image_image]
    rfl
  rw [n,n]
  exact meet g l ⟨i,rfl⟩ ⟨j,rfl⟩

#print axioms physical_tree
#print axioms cut_contact
#print axioms folded_contact

end TriangleTree.SmallTest
