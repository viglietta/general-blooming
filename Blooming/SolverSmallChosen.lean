import SolverSmallWorking
import SolverSmallPosition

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

structure Selected {k : ℕ} {u : ℝ} {J : SingleCut.Instance k} (C : Casing J u)
    (R : Marks (Casing.Site J)) (M c d cap t ε : ℝ) : Prop where
  pos : 0 < t
  gap : Gap (Casing.complex J) C.position t
  small : 0 < ε
  limit : ε ≤ cap
  general : General (R.position C.position t ε)
  ball : BoundsBall (mesh (Casing.complex J) (R.position C.position t ε))
  folded : Gap (Casing.complex J) (R.position C.position t ε) (t/2)
  same : R.Same C.position (R.position C.position t ε)
  nearby : ∀ i, dist (R.position C.position t ε i) (C.position i) < ε
  works : ∃ A D B v, Budget (net J) (C.position ∘ Casing.sew J)
      (R.position C.position t ε ∘ Casing.sew J) C.surface A D B ε d ∧
    Budget.Robust (net J) (C.position ∘ Casing.sew J)
      (R.position C.position t ε ∘ Casing.sew J) A D B ε M c v

variable {cap : X → ℝ}

include b in
theorem selected_of (mark : ∀ x, (R x).Anchored (C x).position)
    (initial : ∀ x, 0 < t x ∧ Gap (Casing.complex (I x)) (C x).position (t x))
    (small : ∀ x, 0 < ε x ∧ ε x ≤ cap x ∧ Works C M c d x (ε x)) (x : X) :
    Selected (C x) (R x) (M x) (c x) (d x) (cap x) (t x) (ε x) := by
  obtain ⟨p,g⟩ := initial x
  obtain ⟨q,e,h⟩ := small x
  obtain ⟨u,v,w,l,f,_⟩ := (R x).perturb (mark x) p q g ((C x).mesh_ball (b x))
  exact ⟨p,g,q,e,u,l,f,v,w,h _ (fun i => (w i).le)⟩

#print axioms selected_of

end TriangleTree.SmallTest
