import SolverBookSwing
import SolverBookWinding
import DividerPoseSafeCore

noncomputable section
namespace TriangleTree.Book.Clear
open FreeNet.Distributed.Twelve hiding reach
open SaddleKin SaddleMount SaddleMount.DividerPose
open Attach Backbone Real
open scoped Classical
set_option maxHeartbeats 610000
set_option synthInstance.maxSize 512
variable {a b p q : V} {r θ : ℝ}

def tangentAt (K : ℝ) (v : V) := v.z = K * (v.x-v.y)

theorem tangent_diff (u : Front.depth r a = 0) (v : Front.depth r p = 0) :
    tangentAt (r^10) (sub p a) := by
  simp only [Front.depth,Q] at u v
  simp only [tangentAt,sub]
  linarith only [u,v]

theorem tangent_axis (u : Front.depth r a = 0) (v : Front.depth r b = 0) :
    tangentAt (r^10) (direction a b) := by
  have h := tangent_diff u v
  unfold tangentAt at h
  simp only [tangentAt,direction,sm,h]
  ring

theorem rotate_depth {d w : V} {K : ℝ} (c : tangentAt K d) (e : tangentAt K w)
    (s t : ℝ) :
    let V' := transform d s t w
    K * (V'.x - V'.y) - V'.z = -s * (1+2*K^2) * (cross d w).z := by
  unfold tangentAt at c e
  simp only [transform,add,sm,cross,c,e]
  ring

theorem rotate_area {d w : V} {K : ℝ} (c : tangentAt K d) (e : tangentAt K w)
    (s t : ℝ) :
    (cross d (transform d s t w)).z =
      (1-t*SaddleKin.sq d + s*K*(d.x+d.y)) * (cross d w).z := by
  unfold tangentAt at c e
  simp only [transform,add,sm,cross,c,e,SaddleKin.sq,dot]
  ring

theorem depth_move (u : Front.depth r a = 0) (v : Front.depth r b = 0)
    (w : Front.depth r p = 0) (θ : ℝ) :
    Front.depth r ((swing a b θ).move p) =
    -sin θ * (1+2*(r^10)^2) * (1 / span a b * projected a b p) := by
  have e := rotate_depth (tangent_axis u v) (tangent_diff u w) (sin θ) (1-cos θ)
  have f : (cross (direction a b) (sub p a)).z = 1 / span a b * projected a b p := by
    simp only [direction,sm,cross,projected]
    ring
  dsimp only at e
  rw [f] at e
  simp only [Front.depth,Q] at u
  simp only [swing,Front.depth,Q,Pivot.move,add]
  linarith only [u,e]

theorem area_move (h : Backbone r a b) (u : Front.depth r a = 0) (v : Front.depth r b = 0)
    (w : Front.depth r p = 0) (θ : ℝ) :
    projected a b ((swing a b θ).move p) =
      (cos θ + sin θ*r^10*((direction a b).x+(direction a b).y)) * projected a b p := by
  have e := rotate_area (tangent_axis u v) (tangent_diff u w) (sin θ) (1-cos θ)
  rw [h.unit,mul_one,sub_sub_cancel] at e
  have f (q : V) : (cross (direction a b) (sub q a)).z = 1/span a b * projected a b q := by
    simp only [direction,sm,cross,projected]
    ring
  rw [← differences,(fixed a b θ).1,f,f] at e
  apply mul_left_cancel₀ (one_div_ne_zero h.positive.ne')
  rw [e,mul_left_comm]

theorem only_axis (h : Backbone r a b) (u : Front.depth r a = 0) (v : Front.depth r b = 0)
    (w : Front.depth r p = 0) (z : Front.depth r q = 0)
    (s : projected a b p ≤ 0) (t : projected a b q ≤ 0)
    (lo : 0 < θ) (hi : θ ≤ π) (meet : (swing a b θ).move p = q) :
    projected a b p = 0 ∧ projected a b q = 0 := by
  have e := area_move h u v w θ
  rw [meet] at e
  rcases hi.eq_or_lt with m|m
  · rw [m,cos_pi,sin_pi,zero_mul,zero_mul,add_zero] at e
    constructor <;> linarith only [s,t,e]
  have d := depth_move u v w θ
  rw [meet,z] at d
  have a₁ : -sin θ * (1+2*(r^10)^2) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (sin_pos_of_pos_of_lt_pi lo m).ne') (by positivity)
  have a₂ := (mul_eq_zero.mp ((mul_eq_zero.mp d.symm).resolve_left a₁)).resolve_left
    (one_div_ne_zero h.positive.ne')
  exact ⟨a₂,by rw [e,a₂,mul_zero]⟩

#print axioms only_axis
end TriangleTree.Book.Clear
