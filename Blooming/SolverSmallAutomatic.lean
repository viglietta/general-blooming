import SolverSmallChosen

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

open Book.BridgeMotion
open Deform (Gap Marks BoundsBall General mesh)
variable {R : ∀ x, Marks (Casing.Site (I x))} {ε : X → ℝ}

variable {cap : X → ℝ}

include h ord a b in
theorem automatic (mr : MarkData s R) (mark : ∀ x, (R x).Anchored (C x).position)
    (z : Scalar s cap) (zp : ∀ x, 0 < cap x)
    (u : Scalar s M) (v : Scalar s c) (m : Scalar s d)
    (cp : ∀ x, 0 < c x) (dp : ∀ x, 0 < d x) :
    ∃ t ε, Scalar s t ∧ Scalar s ε ∧
      OnSites s (fun x => (R x).position (C x).position (t x) (ε x)) ∧
      ∀ x, Selected (C x) (R x) (M x) (c x) (d x) (cap x) (t x) (ε x) := by
  obtain ⟨t,w,j⟩ := jacket_gap C h ord a b
  have y := shell_motion C h ord a b w j u v m cp dp
  obtain ⟨ε,r,g⟩ := (Safe.cap z zp).and y
  have f := position_read (p:=fun x => (C x).position) (site_list h ord) a mr w r
  exact ⟨t,ε,w,r,f,selected_of C b mark j
    (ε:=ε) (cap:=cap) (M:=M) (c:=c) (d:=d)
    (fun x => ⟨(g x).1,(g x).2 _ (g x).1 le_rfl⟩)⟩

#print axioms automatic

end TriangleTree.SmallTest
