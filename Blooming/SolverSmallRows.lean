import SolverSmallProper
import SolverSmallJacket
import SolverFanBallInitial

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
open Book.Jacket Book.Development Book.Development.Address
open Growth.Cover (Skin net actual)
open Blade.Joint (Corner)
open Bridge
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
variable {k : ℕ} {I : SingleCut.Instance k} {μ : ℝ}

theorem covered (I : SingleCut.Instance k) :
    Deform.Covered (Set.range (net I).corners) (Casing.complex I) (Casing.sew I) := by
  rintro _ ⟨i,rfl⟩
  refine ⟨_,⟨i,rfl⟩,?_⟩
  rw [actual]
  rintro _ ⟨j,rfl⟩
  exact ⟨j,rfl⟩

theorem nominal (C : Casing I μ) (a : C.Closed) :
    Reader.Rows (chart I) (C.position ∘ Casing.sew I) C.surface := by
  obtain ⟨d,l,g⟩ := C.positive_gap a
  refine ⟨fun i c => (C.read_surface a i c).symm,?_⟩
  intro i
  have e : C.surface i = Casing.initial I C.position i := by
    have u := C.read_surface a i .apex
    have v := C.read_surface a i .lo
    have w := C.read_surface a i .hi
    unfold Casing.initial
    rw [u,v,w]
    rfl
  rw [e]
  have t := Casing.site_inj I i
  refine face_proper (i:=Casing.siteIDs I i .apex) (j:=Casing.siteIDs I i .lo)
    (k:=Casing.siteIDs I i .hi) (t.ne ?_) (t.ne ?_) (t.ne ?_) l g
    (show Casing.patches I i ∈ Casing.complex I from ⟨i,rfl⟩)
    ⟨.apex,rfl⟩ ⟨.lo,rfl⟩ ⟨.hi,rfl⟩ <;> intro h <;> cases h

#print axioms covered
#print axioms nominal

end TriangleTree.SmallTest
