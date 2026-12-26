import SolverSmallMesh
import SolverBookAddressSew
import SolverFanBallPatch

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
open SaddleKin (point)
open Blade.Joint (Corner)
open Growth.Cover (Skin)
open Book.Jacket Book.Development.Address Book.Output
open Bridge
variable {n : X → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
    (h : Computes s (fun x => NCLWord.encode (I x))) (ord : ∀ x, Serial.Policy (I x))
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096

theorem read_spatial {p : X → Point} (a : VectorData s (fun x => point (p x))) :
    ∀ j, Scalar s (fun x => coord (p x) j) := by
  rintro (_|(_|_))
  · exact a.fst
  · exact a.snd
  exact a.thd

include h ord
theorem shell_read {p : ∀ x, Casing.Site (I x) → Point}
    (a : VectorData (Book.Output.family s (fun x => Casing.Site (I x)))
      (fun y => point (p y.1 y.2))) :
    ReadPoints (A:=fun x => Skin (I x)) s (fun x i => p x ∘ Casing.siteIDs (I x) i) := by
  intro c z
  let j := fun y : Sigma (fun x => Skin (I x)) =>
    (⟨y.1,Casing.siteIDs (I y.1) y.2 c⟩ : Sigma (fun x => Casing.Site (I x)))
  exact (read_spatial (p:=fun y => p y.1 y.2) a z).lift j
    ((Computes.outer s (names I)).pair (site_names h ord c))

theorem shell_scale {p : ∀ x, Casing.Site (I x) → Point}
    (a : VectorData (Book.Output.family s (fun x => Casing.Site (I x)))
      (fun y => point (p y.1 y.2))) :
    ∃ t : X → ℝ, Scalar s t ∧ ∀ x, 0 < t x ∧
      ((∃ e > 0, Deform.Gap (Casing.complex (I x)) (p x) e) →
        Deform.Gap (Casing.complex (I x)) (p x) (t x)) := by
  let : Fintype Corner := ⟨{.apex,.lo,.hi},by rintro (_|_|_) <;> simp⟩
  exact mesh_scale (V:=fun x => Casing.Site (I x)) (p:=p)
    (f:=fun x => Casing.siteIDs (I x)) (skin_list h ord) (shell_read h ord a)

#print axioms shell_scale

end TriangleTree.SmallTest
