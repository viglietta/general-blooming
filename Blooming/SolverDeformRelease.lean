import SolverDeformRates
import SolverDeformMerge

noncomputable section
namespace TriangleTree.Deform
open SaddleShell (Point)
open scoped NNReal Classical
open Metric Set
set_option maxHeartbeats 240000

variable {α : Type} [Fintype α] {K : Set (Set α)} {d : ℝ}
  {u v : α → ℝ} {p q : α → Point}

variable {L M c η t : ℝ} {x a : α → Point}

theorem place_near (h : Allowed K u) (w : total u = 1)
    (b : ∀ i, dist (p i) (x i) ≤ d) : dist (place p u) (place x u) ≤ d := by
  have e : ∀ i, ‖(p-x) i‖ ≤ d := by simpa only [Pi.sub_apply,← dist_eq_norm] using b
  rw [dist_eq_norm,← place_movement]
  exact (place_limit h e).trans (by rw [w,mul_one])

theorem place_inc (h : Allowed K u) (w : total u = 1)
    (b : ∀ i, dist (q i - a i) (p i - x i) ≤ d) :
    dist (place q u - place a u) (place p u - place x u) ≤ d := by
  rw [← place_movement,← place_movement]
  exact place_near h w (p:=q-a) (x:=p-x) b

theorem release (l : 0 ≤ L) (m : L ≤ 1)
    (start : Slow K x a L) (clear : Gap K p (c*t))
    (speed : ∀ i, dist (p i) (x i) ≤ M*t)
    (rate : ∀ i, dist (q i - a i) (p i - x i) ≤ η*t) :
    Gap K q (((1-L)*c-2*L*M-2*η)*t) := by
  intro u v h k r z y
  have t0 := start u v h k z y
  rw [place_movement,place_movement] at t0
  exact change _ _ _ _ _ _ _ _ m l (clear u v h k r z y)
    (place_near h z speed) (place_near k y speed) t0
    (place_inc (q:=q) (a:=a) (p:=p) (x:=x) h z rate)
    (place_inc (q:=q) (a:=a) (p:=p) (x:=x) k y rate)

#print axioms release
end TriangleTree.Deform
