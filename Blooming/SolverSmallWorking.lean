import SolverSmallRows
import SolverSmallMotion
import SolverSmallPrice
import SolverBookReaderWriter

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
open Book.Jacket Book.Development Book.Development.Address
open Growth.Cover (Skin net)
open Bridge
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
variable {n : X → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
    {μ : X → ℝ} (C : ∀ x, Casing (I x) (μ x))
    (h : Computes s (fun x => NCLWord.encode (I x))) (ord : ∀ x, Serial.Policy (I x))
    (a : OnSites s (fun x => (C x).position)) (b : ∀ x, (C x).Closed)
    {M c d t : X → ℝ}

def Works (C : ∀ x, Casing (I x) (μ x)) (M c d : X → ℝ) :=
  StableChange (A:=fun x => Skin (I x)) (W:=fun x => Casing.Cut (I x))
    (V:=fun x => Casing.Site (I x)) (fun x => net (I x)) (fun x => Casing.sew (I x))
    (fun x => (C x).surface) (fun x => (C x).position) M c d

include a b h ord in
theorem shell_motion (l : Scalar s t) (positive : ∀ x, 0 < t x ∧
      Deform.Gap (Casing.complex (I x)) (C x).position (t x))
    (u : Scalar s M) (v : Scalar s c) (m : Scalar s d)
    (cp : ∀ x, 0 < c x) (dp : ∀ x, 0 < d x) :
    Safe s (Works C M c d) := by
  have r := fun x => nominal (C x) (b x)
  exact motion_scale (K:=fun x => Casing.complex (I x))
    (P:=fun x => net (I x)) (sew:=fun x => Casing.sew (I x))
    (g:=fun x => (C x).surface) (r:=fun x => (C x).position)
    (skin_list h ord) (site_list h ord) (material_read h ord r a)
    (fun x => (r x).proper) a (fun x => covered (I x)) l positive u v m cp dp

#print axioms shell_motion

end TriangleTree.SmallTest
