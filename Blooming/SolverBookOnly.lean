import SolverBookSupport

noncomputable section
namespace TriangleTree.Book.Clear
open FreeNet.Distributed.Twelve hiding reach
open SaddleKin SaddleMount SaddleMount.DividerPose
open Attach Backbone Real
open scoped Classical
set_option maxHeartbeats 610000
set_option synthInstance.maxSize 512
variable {a b p q : V} {r θ : ℝ}

open FanSample.Deck
open SaddleKin (point)

variable {L R : Set Pt}

variable (h : Spine r a b) (lo : 0 < θ) (hi : θ ≤ π)
include h lo hi

theorem row_touch (k : Cone .left a p) (l : RightPins r a b R) (m : coords q ∈ convexHull ℝ R)
    (phase : Narrow θ ∨ Front.depth r p = 0) (meet : (swing a b θ).move p = q) :
    p = a ∧ q = a ∧ coords a ∈ R := by
  have g := right_axis h l m
  have u : p = a := by
    rcases phase with s|s
    · exact (left_wall h.toBackbone s k).2 (by rw [meet]; exact right_screened h l m)
    have f := cone_left h.toBackbone k
    exact f.2 (only_axis h.toBackbone h.start h.stop s g.level f.1 g.side lo hi meet).1
  rw [u,(fixed a b θ).1] at meet
  refine ⟨u,meet.symm,?_⟩
  rw [← meet] at g
  exact endpoint (.inl rfl) (g.labels (by simp [projected,cross,sub]))

theorem col_touch (k : Cone .right b q) (l : LeftPins r a b L) (m : coords p ∈ convexHull ℝ L)
    (phase : Narrow θ ∨ Front.depth r q = 0) (meet : (swing a b θ).move p = q) :
    p = b ∧ q = b ∧ coords b ∈ L := by
  have g := left_axis h l m
  have u : q = b := by
    rcases phase with s|s
    · exact (right_wall k).2 (by rw [← meet]; exact left_screened h s l m)
    have f := cone_right h.toBackbone k
    exact f.2 (only_axis h.toBackbone h.start h.stop g.level s g.side f.1 lo hi meet).2
  have z : p = b := by
    have w : (opened h.toBackbone θ).f (coords p) = (opened h.toBackbone θ).f (coords b) := by
      rw [opened_apply,opened_apply,meet,u,(fixed a b θ).2]
    exact congrArg SaddleKin.point ((opened h.toBackbone θ).injective w)
  rw [z] at g
  exact ⟨z,u,endpoint (.inr rfl) (g.labels (by simp [projected,cross,sub,mul_comm]))⟩

#print axioms row_touch
#print axioms col_touch
end TriangleTree.Book.Clear
