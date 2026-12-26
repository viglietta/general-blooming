import SolverFanMeshSamples

noncomputable section
namespace TriangleTree.Deform
open SaddleShell (Point)
open TriangleTree.Blade.Joint (Corners Corner PrivateInteriors Shift starts)
open scoped Classical
set_option maxHeartbeats 300000

structure Selected {α β ι : Type} (K : Set (Set α)) (p q : α → Point)
    (a b x y : ι → Face) (D : FiniteDrawing.Data β) (j : ι → β) where
  L : β → Set α
  N : ι → Corner → α
  included : ∀ i, L i ∈ K
  samples : ∀ i, starts D i = q '' (L i)
  labels : Function.Injective j
  each : ∀ i, L (j i) = {N i .apex,N i .lo,N i .hi}
  proper : ∀ i, Function.Injective (N i)
  unique : ∀ i k, L (j i) ⊆ L k → k = j i
  before : ∀ i (c : Corner), c.get (a i) = p (N i c)
  given : ∀ i (c : Corner), c.get (x i) = q (N i c)
  present : ∀ i (c : Corner), (c.get (x i),c.get (y i)) ∈ D (j i)
  retained : ∀ i k (c l : Corner), c.get (a i) = l.get (a k) →
    c.get (b i) = l.get (b k) → N i c = N k l ∧ c.get (y i) = l.get (y k)

namespace Selected
variable {α β ι : Type} {K : Set (Set α)} {p q : α → Point}
    {a b x y : ι → Face} {D : FiniteDrawing.Data β} {j : ι → β}
    (F : Selected K p q a b x y D j) {M : Marks α} {d r : ℝ}

def marked (M : Marks α) (i : ι) :=
  ∀ c, F.N i c = M.a ∨ F.N i c = M.b ∨ F.N i c = M.c ∨ F.N i c = M.d

include F

theorem still {i : ι} (h : M.Same p q) (m : F.marked M i) : x i = a i :=
  Marks.fixed_face (L:=F.N) h (F.before i) (F.given i) m

theorem shift (l : ∀ i, dist (q i) (p i) ≤ r^100/2) : Shift a b x y r :=
  assigned_shift (L:=F.N) l F.before F.given F.retained

theorem private_mesh [Fintype α] (M : Marks α) (g : Gap K q d) (pos : 0 < d)
    (h : General q) : Corners D j x y ∧ PrivateInteriors D j x :=
  g.samples (L:=F.L) (N:=F.N) pos h M F.included F.samples F.labels F.each
    F.proper F.unique F.given F.present

#print axioms shift
#print axioms private_mesh
end Selected
end TriangleTree.Deform
