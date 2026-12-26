import SolverSmallAccept
import SolverBookBridgeBudget

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

open SaddleShell (Point)
open Book.Development Book.BridgeMotion
open Blade.Joint (Corner)
open Blade.Joint.Error (Close)
open Growth (Patch)
open Deform (Covered Gap)
variable {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β]
    {P : Patch ι α} {p q : β → Point} {sew : α → β}
    {K : Set (Set β)} {f : ι → Face} {A D B M c g d δ : ℝ}

structure Shape (f : ι → Face) (p : β → Point) (A D B : ℝ) : Prop where
  edge : 0 < A
  area : 0 < D
  extent : 0 < B
  bounded : ∀ x, Close (p x) B
  size : ∀ i, D ≤ radius (normal (f i))
  between : ∀ i (c d : Corner), c ≠ d → A ≤ radius (c.get (f i) - d.get (f i))

omit [Fintype α] [Fintype β] in
theorem budget (a : Shape f p A D B)
    (u : Accept A D B M c g d (Fintype.card ι) δ)
    (v : ∀ i, dist (q i) (p i) ≤ δ) :
    Budget P (p ∘ sew) (q ∘ sew) f A D B δ d :=
  ⟨a.edge,a.area,u.1,fun i => a.bounded (sew i),fun i => v (sew i),
    a.size,a.between,u.2.1,u.2.2.1⟩

theorem robust (a : 0 < δ) (b : 0 < g) (l : Gap K p g)
    (k : Covered (Set.range P.corners) K sew)
    (u : Accept A D B M c g d (Fintype.card ι) δ)
    (v : ∀ i, dist (q i) (p i) ≤ δ) :
    Budget.Robust P (p ∘ sew) (q ∘ sew) A D B δ M c (δ*(2/g)) := by
  have m : 0 ≤ δ*(2/g) := by positivity
  refine ⟨m,u.2.2.2.1,Deform.Slow.cut k (l.slow m ?_),u.2.2.2.2⟩
  intro i
  apply (v i).trans_eq
  field_simp

#print axioms budget
#print axioms robust

end TriangleTree.SmallTest
