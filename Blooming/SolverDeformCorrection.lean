import ShellBall
import Mathlib.Topology.MetricSpace.Lipschitz

noncomputable section
namespace TriangleTree.Deform
open SaddleShell (Point)
open scoped NNReal Classical
open Metric Set
set_option maxHeartbeats 240000

theorem correction (f : Point → Point)
    (small : ∀ x y, dist (f x) (f y) ≤ (1/2 : ℝ) * dist x y) :
    ∃ z, f z = z := by
  have cont : Continuous f := (LipschitzWith.of_dist_le_mul (K:=(1/2 : ℝ≥0))
    (f:=f) (by simpa using small)).continuous
  let R := 2*dist (f 0) 0
  have keep (x : Point) (h : x ∈ closedBall (0 : Point) R) : f x ∈ closedBall (0 : Point) R := by
    rw [mem_closedBall] at h ⊢
    unfold R at *
    linarith only [h,dist_triangle (f x) (f 0) 0,small x 0]
  have ne : (closedBall (0 : Point) R).Nonempty :=
    ⟨0,mem_closedBall_self (by unfold R; positivity)⟩
  obtain ⟨z,hz,best⟩ := (isCompact_closedBall (0 : Point) R).exists_isMinOn ne
    (cont.dist continuous_id).continuousOn
  have l : dist (f z) z ≤ dist (f (f z)) (f z) := best (keep z hz)
  exact ⟨z,dist_le_zero.mp (by linarith only [l,small (f z) z])⟩

theorem extend {g : Point → Point} {s : Set Point} {K : ℝ≥0}
    (h : LipschitzOnWith K g s) : ∃ f, LipschitzWith K f ∧ EqOn g f s := by
  have c : LipschitzOnWith K (fun x => (g x).1) s := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    refine le_trans ?_ (h.dist_le_mul x hx y hy)
    rw [Prod.dist_eq]
    exact le_max_left _ _
  have d : LipschitzOnWith K (fun x => (g x).2.1) s := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    refine le_trans ?_ (h.dist_le_mul x hx y hy)
    rw [Prod.dist_eq,Prod.dist_eq]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have e : LipschitzOnWith K (fun x => (g x).2.2) s := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    refine le_trans ?_ (h.dist_le_mul x hx y hy)
    rw [Prod.dist_eq,Prod.dist_eq]
    exact (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨a,u,p⟩ := c.extend_real
  obtain ⟨b,v,q⟩ := d.extend_real
  obtain ⟨f,w,r⟩ := e.extend_real
  exact ⟨fun x => (a x,b x,f x),by simpa only [max_self] using u.prodMk (v.prodMk w),
    fun x hx => Prod.ext (p hx) (Prod.ext (q hx) (r hx))⟩

#print axioms correction
#print axioms extend
end TriangleTree.Deform
