import SolverBookCone
import SolverBookAperture

noncomputable section
namespace TriangleTree.Book.Clear
open FreeNet.Distributed.Twelve hiding reach
open SaddleKin SaddleMount SaddleMount.DividerPose
open Attach Backbone Real
open scoped Classical
set_option maxHeartbeats 610000
set_option synthInstance.maxSize 512
variable {a b p q : V} {r θ : ℝ}

private theorem side_estimate {x y s t L : ℝ} (u : |x| ≤ y/20) (v : 0 ≤ y)
    (_g : 0 < L) (f : s ≤ -(L/2)) (h : |t| ≤ 2*L) :
    s*y - t*x ≤ -(L/4)*y := by
  have w := Pair.abs_prod h u
  linarith only [mul_le_mul_of_nonneg_right f v,abs_le.mp w,mul_nonneg _g.le v]

theorem cone_left (h : Backbone r a b) (u : Cone .left a p) :
    projected a b p ≤ 0 ∧ (projected a b p = 0 → p = a) := by
  have g := reach_pos h.pos
  have w : 0 ≤ p.y-a.y := u.nonneg
  have f : b.x-a.x ≤ -(reach r/2) := by linarith only [g,h.bx,abs_le.mp h.ax]
  have k : |b.y-a.y| ≤ 2*reach r := by
    rw [abs_le]
    constructor <;> linarith only [g,h.ay,abs_le.mp h.bySide]
  have y : projected a b p ≤ -(reach r/4)*(p.y-a.y) := side_estimate u.width w g f k
  have s : 0 < reach r/4 := by positivity
  refine ⟨y.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr s.le) w),?_⟩
  intro e
  apply u.apex
  change p.y - a.y ≤ 0
  by_contra! c
  exact (mul_neg_of_neg_of_pos (neg_neg_of_pos s) c).not_ge (e.ge.trans y)

theorem cone_right (h : Backbone r a b) (u : Cone .right b q) :
    projected a b q ≤ 0 ∧ (projected a b q = 0 → q = b) := by
  have g := reach_pos h.pos
  have w : 0 ≤ q.x-b.x := u.nonneg
  have f : a.y-b.y ≤ -(reach r/2) := by linarith only [g,h.ay,abs_le.mp h.bySide]
  have k : |a.x-b.x| ≤ 2*reach r := by
    rw [abs_le]
    constructor <;> linarith only [g,h.bx,abs_le.mp h.ax]
  have y : projected a b q ≤ -(reach r/4)*(q.x-b.x) := by
    rw [show projected a b q = (a.y-b.y)*(q.x-b.x) - (a.x-b.x)*(q.y-b.y) by
      simp only [projected,cross,sub]
      ring]
    exact side_estimate u.width w g f k
  have s : 0 < reach r/4 := by positivity
  refine ⟨y.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr s.le) w),?_⟩
  intro e
  apply u.apex
  change q.x - b.x ≤ 0
  by_contra! c
  exact (mul_neg_of_neg_of_pos (neg_neg_of_pos s) c).not_ge (e.ge.trans y)

theorem cone_apart (h : Backbone r a b) (u : Front.depth r a = 0) (v : Front.depth r b = 0)
    (w : Front.depth r p = 0) (z : Front.depth r q = 0)
    (s : Cone .left a p) (t : Cone .right b q)
    (lo : 0 < θ) (hi : θ ≤ π) : (swing a b θ).move p ≠ q := by
  intro e
  obtain ⟨m,n⟩ := only_axis h u v w z (cone_left h s).1 (cone_right h t).1 lo hi e
  rw [(cone_left h s).2 m,(cone_right h t).2 n,(fixed a b θ).1] at e
  have f := congrArg V.x e
  linarith only [abs_le.mp h.ax,h.bx,reach_pos h.pos,f]

#print axioms cone_apart
end TriangleTree.Book.Clear
