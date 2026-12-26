import SolverSmallShape
import SolverTriangularSerialPair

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
open Book.Development
open Book.Attach (PageData)
open Blade.Joint (Corner)
open Blade.Joint.Error (Close)
variable {p : X → Point} {f : X → Face}
set_option synthInstance.maxSize 512

open Growth (Patch)
open Deform (Gap Covered)
open Book.BridgeMotion
variable {V W : X → Type} [∀ x, Layout (V x)] [∀ x, SerialTag (V x)]
    [∀ x, Fintype (A x)] [∀ x, Fintype (V x)] [∀ x, Fintype (W x)]
    {g : ∀ x, A x → Face} {r : ∀ x, V x → Point}
    {P : ∀ x, Patch (A x) (W x)} {sew : ∀ x, W x → V x}
    {K : ∀ x, Set (Set (V x))} {M c d t : X → ℝ}

def StableChange (P : ∀ x, Patch (A x) (W x)) (sew : ∀ x, W x → V x)
    (g : ∀ x, A x → Face) (r : ∀ x, V x → Point) (M c d : X → ℝ) (x : X) (δ : ℝ) :=
  ∀ q : V x → Point, (∀ i, dist (q i) (r x i) ≤ δ) →
    ∃ a e b v, Budget (P x) (r x ∘ sew x) (q ∘ sew x) (g x) a e b δ (d x) ∧
      Budget.Robust (P x) (r x ∘ sew x) (q ∘ sew x) a e b δ (M x) (c x) v

theorem motion_scale
    (L : Listed s A) (H : Listed s V)
    (h : PageData (Computes.extend s (labels A)) (fun y => g y.1 y.2))
    (z : ∀ x i, 0 < Book.Spine.size (g x i))
    (w : VectorData (Computes.extend s (labels V)) (fun y => point (r y.1 y.2)))
    (U : ∀ x, Covered (Set.range (P x).corners) (K x) (sew x))
    (l : Scalar s t) (positive : ∀ x, 0 < t x ∧ Gap (K x) (r x) (t x))
    (u : Scalar s M) (v : Scalar s c) (m : Scalar s d)
    (cp : ∀ x, 0 < c x) (dp : ∀ x, 0 < d x) :
    Safe s (StableChange P sew g r M c d) := by
  obtain ⟨a,e,b,ha,he,hb,sh⟩ := choose_shape (g:=g) (r:=r) L H h z w
  have y := accept ha he hb u v l m L.card (fun x => (sh x).extent) cp dp
  apply y.imp
  intro x δ pos k q moved
  exact ⟨_,_,_,_,budget (P:=P x) (sew:=sew x) (sh x) k moved,
    robust pos (positive x).1 (positive x).2 (U x) k moved⟩

#print axioms motion_scale

end TriangleTree.SmallTest
