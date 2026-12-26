import SolverSmallShell
import SolverFanGapNominal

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

open Book.Jacket
open Bridge
variable {n : X → ℕ} {I : ∀ x, SingleCut.Instance (n x)}
    {μ : X → ℝ} (C : ∀ x, Casing (I x) (μ x))
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096

theorem jacket_gap
    (h : Computes s (fun x => NCLWord.encode (I x))) (ord : ∀ x, Serial.Policy (I x))
    (a : VectorData (Book.Output.family s (fun x => Casing.Site (I x)))
      (fun y => SaddleKin.point ((C y.1).position y.2))) (b : ∀ x, (C x).Closed) :
    ∃ t : X → ℝ, Scalar s t ∧ ∀ x, 0 < t x ∧
      Deform.Gap (Casing.complex (I x)) (C x).position (t x) := by
  obtain ⟨t,r,g⟩ := shell_scale (p:=fun x => (C x).position) h ord a
  exact ⟨t,r,fun x => ⟨(g x).1,(g x).2 ((C x).positive_gap (b x))⟩⟩

#print axioms jacket_gap

end TriangleTree.SmallTest
