import SolverFanBallMesh
import SolverFanBallInside
import SolverFanBallCycle

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell Set
open scoped Classical
set_option maxHeartbeats 340000
set_option maxRecDepth 4096

namespace Fill
open FanSample.Deck (vertices)
variable {n : ℕ} {ι : Type} (Q : Polygon n) (D : Mesh ι n)

def union (g : ι → Face) := ⋃ i, convexHull ℝ (vertices (g i))

theorem Polygon.contains {P : Point} (p : Q.accepts P)
    (height : ∀ i, (Q.X i).2.2 = P.2.2) : P ∈ union (D.face Q.X) := by
  let G (i j : ℕ) := 0 ≤ Q.sign * det (Q.X (index n i)) (Q.X (index n j)) P
  have one (i j : ℕ) : G i j ∨ G j i := by
    change 0 ≤ _ ∨ 0 ≤ Q.sign * det (Q.X (index n j)) (Q.X (index n i)) P
    rw [swap,mul_neg,neg_nonneg]
    exact le_total _ _
  have edge (i : ℕ) (h : i < n) : G i (i+1) := by
    unfold G
    rw [index_step h]
    exact Q.oriented _ p
  have last : G n 0 := by
    unfold G
    rw [index_wrap n]
    exact Q.oriented _ p
  obtain ⟨i,x,y,z⟩ := D.closed G one edge last
  obtain ⟨a,b,c⟩ := D.ordered i
  exact mem_iUnion.mpr ⟨i,inside (height _) (height _) (height _) Q.sign_ne
    (Q.distinct (index_ne a (b.le.trans c)) (index_ne b c) (index_ne (a.trans b) c))
    x y z⟩

theorem face_subset (X : Fin (n+1) → Point) {V : Set Point}
    (cv : Convex ℝ V) (f : ∀ i, X i ∈ V) : union (D.face X) ⊆ V := by
  apply iUnion_subset
  intro i
  refine convexHull_min ?_ cv
  intro x hx
  rcases hx with rfl|rfl|rfl <;> exact f _

theorem Polygon.triangles {V : Set Point} (cv : Convex ℝ V) (f : ∀ i, Q.X i ∈ V)
    (p : ∀ P ∈ V, Q.accepts P) (z : ∀ P ∈ V, ∀ i, (Q.X i).2.2 = P.2.2) :
    V = union (D.face Q.X) :=
  Set.Subset.antisymm (fun x hx => Q.contains D (p x hx) (z x hx)) (face_subset D Q.X cv f)

#print axioms Polygon.triangles
end Fill
end TriangleTree.Book.Jacket
