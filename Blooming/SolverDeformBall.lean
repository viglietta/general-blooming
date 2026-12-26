import SolverDeformRealize

noncomputable section
namespace TriangleTree.Deform
open SaddleShell (Point)
open scoped NNReal Classical
open Metric Set
set_option maxHeartbeats 240000

variable {α : Type} [Fintype α] {K : Set (Set α)} {d : ℝ}
  {u v : α → ℝ} {p q : α → Point}

open SaddleShell (center3)

def BoundsBall (A : Set Point) : Prop :=
  ∃ B : Set Point, ∃ b : closedBall center3 (1/2) ≃ₜ B,
    ∃ s : sphere center3 (1/2) ≃ₜ A, ∀ P, (s P : Point) =
      (b ⟨P.1,sphere_subset_closedBall P.2⟩ : Point)

theorem BoundsBall.map {A : Set Point} (h : BoundsBall A) (U : Point ≃ₜ Point) :
    BoundsBall (U '' A) := by
  obtain ⟨B,b,s,l⟩ := h
  exact ⟨U '' B,b.trans (U.image B),s.trans (U.image A),fun P => congrArg U (l P)⟩

theorem Gap.ball (g : Gap K p d) (small : ∀ i, dist (q i) (p i) ≤ d/4)
    (h : BoundsBall (mesh K p)) : BoundsBall (mesh K q) := by
  obtain ⟨U,l⟩ := g.realize small
  rw [← l.image]
  exact h.map U

theorem Gap.survives (g : Gap K p d) (small : ∀ i, dist (q i) (p i) ≤ d/4) :
    Gap K q (d/2) := by
  intro u v a b r t s
  have bound (z : α → ℝ) (k : Allowed K z) (m : total z = 1) :
      dist (place q z) (place p z) ≤ d/4 := by
    have l : ∀ i, ‖(q-p) i‖ ≤ d/4 := by
      simpa only [Pi.sub_apply,← dist_eq_norm] using small
    rw [dist_eq_norm,← place_movement]
    exact (place_limit k l).trans (by rw [m,mul_one])
  have y := bound _ a t
  rw [dist_comm] at y
  linarith only [g _ _ a b r t s,y,bound _ b s,
    dist_triangle (place p u) (place q u) (place p v),
    dist_triangle (place q u) (place q v) (place p v)]

#print axioms Gap.ball
#print axioms Gap.survives
end TriangleTree.Deform
