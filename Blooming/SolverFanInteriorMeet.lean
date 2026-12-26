import SolverFanInteriorHull

noncomputable section
namespace TriangleTree.Blade.Joint
open SaddleShell (Point)
open Book.Spine (size side area ip edge radial bary side_weight lagrange)
open FanSample.Deck (vertices)
open FiniteDrawing (Data polygon single)
set_option maxHeartbeats 360000
variable {ι α : Type} {D : Data α} {i : ι → α} {F : ι → Face}
    {f : Face} {u v : Weights} {S : Set Point}

def starts (D : Data α) (q : α) : Set Point :=
  Prod.fst '' (↑(D q) : Set (Point × Point))

theorem private_of_meet
    (proper : ∀ k, 0 < size (F k))
    (meet : ∀ k q, convexHull ℝ (vertices (F k)) ∩ polygon D q ⊆
      convexHull ℝ (vertices (F k) ∩ starts D q))
    (unique : ∀ k q, vertices (F k) ⊆ starts D q → q = i k) :
    PrivateInteriors D i F := by
  intro k w middle pos q hm
  have m := FanSample.Deck.atPoint_mem (F k) (w := w) pos.le middle.1.le middle.2.le
  exact unique k q (owns (proper k) pos middle (meet k q ⟨m,hm⟩))

theorem Corners.private_of_meet {G : ι → Face} (c : Corners D i F G)
    (meet : ∀ k q, polygon D (i k) ∩ polygon D q ⊆
      convexHull ℝ (starts D (i k) ∩ starts D q))
    (corners : ∀ k, starts D (i k) = vertices (F k))
    (unique : ∀ k q, starts D (i k) ⊆ starts D q → q = i k) :
    PrivateInteriors D i F := by
  refine Joint.private_of_meet c.proper ?_ ?_
  · intro k q
    rw [← corners k]
    exact meet k q
  intro k q
  rw [← corners k]
  exact unique k q

theorem shell_private {J : α → Face}
    (corners : ∀ q, starts D q = vertices (J q))
    (proper : ∀ k, 0 < size (J (i k)))
    (meet : ∀ k q, convexHull ℝ (vertices (J (i k))) ∩ convexHull ℝ (vertices (J q)) ⊆
      convexHull ℝ (vertices (J (i k)) ∩ vertices (J q)))
    (unique : ∀ k q, vertices (J (i k)) ⊆ vertices (J q) → q = i k) :
    PrivateInteriors D i (J ∘ i) := by
  refine private_of_meet proper ?_ ?_
  · intro k q
    change _ ∩ convexHull ℝ (starts D q) ⊆ _
    rw [corners q]
    exact meet k q
  intro k q
  rw [corners q]
  exact unique k q

#print axioms private_of_meet
#print axioms shell_private
end TriangleTree.Blade.Joint
