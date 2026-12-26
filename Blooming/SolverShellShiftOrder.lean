import SolverShellShiftExposure

noncomputable section
namespace FreeNet.Distributed.Twelve.Strip
open SaddlePolygon SaddlePolygon.Boundary SaddleMount SaddleMount.GuardChord
set_option maxHeartbeats 350000
variable {J : Type} {r : ℝ} (D : Strip r J)

theorem residual_nonneg {j : J} (hj : j ∈ D.active) {p : Point} (h : D.admissible p) :
    0 ≤ D.residual j p := by
  rcases h with rfl|rfl|⟨k,hk,x,a,b,rfl⟩
  · exact (D.residual_joint hj (by norm_num)).le
  · exact (D.residual_joint hj (by norm_num)).le
  by_cases e : j = k
  · subst k
    exact (D.residual_on j x).ge
  exact (D.residual_other hj hk e (D.in_range a b)).le

theorem site_order {j k : J} {x y : ℝ} (h : D.site j < D.site k)
    (a : |x-D.site j| ≤ 5*r^24) (b : |y-D.site k| ≤ 5*r^24) : x < y := by
  have ne : j ≠ k := fun e => h.ne (congrArg D.site e)
  rcases D.sep j k ne with t|t
  · linarith only [t,abs_le.mp a,abs_le.mp b,D.small.drop 24 0]
  · linarith only [h,t]

private theorem turn_residual {p u v : Point} {j : J} (z : D.residual j u = 0) :
    D.s * turn p u v =
    (u.1-p.1)*D.residual j v + (v.1-u.1)*D.residual j p := by
  unfold turn residual Line.atX at *
  linear_combination (p.1-v.1)*z

private theorem leftmost {j : J} {x : ℝ} (a : D.l j ≤ x) :
    (D.joint (1/2)).1 ≤ x := by
  have h := (attachment_range D.small D.lo D.hi (by norm_num : |(1:ℝ)/2| ≤ 1/2)).2
  have p := (sample_bounds D.small (D.first j) (D.last j)
    (abs_le.mp (D.bands j).1).1 (D.bands j).2).1
  refine le_trans ?_ a
  change -GuardChord.reach r * D.u + 1/2 ≤ GuardChord.left r (D.site j) (D.band j).lo
  linarith only [p,h,reach_big D.small]

theorem nonnegative_turn {u v : Point} (hu : D.admissible u) (hv : D.admissible v)
    (front : u ≠ D.joint (1/2)) (back : u ≠ D.joint (-(1/2))) (h : u.1 ≤ v.1) :
    0 ≤ D.s * turn (D.joint (1/2)) u v := by
  rcases (hu.resolve_left front).resolve_left back with ⟨j,hj,x,a,_,rfl⟩
  rw [D.turn_residual (D.residual_on j x)]
  exact add_nonneg
    (mul_nonneg (sub_nonneg.mpr (D.leftmost a)) (D.residual_nonneg hj hv))
    (mul_nonneg (sub_nonneg.mpr h) (D.residual_joint hj (by norm_num)).le)

namespace Polygon
variable {D} (P : D.Polygon)

theorem signed_lt {i j : P.poly.Vertex} (ia : i ≠ P.edge) (ib : i ≠ P.poly.next P.edge)
    (ja : j ≠ P.edge) (jb : j ≠ P.poly.next P.edge)
    (h : P.poly.before P.edge i j) : D.s * i.val.1 < D.s * j.val.1 := by
  have vi := P.original _ (P.subset i.property)
  have vj := P.original _ (P.subset j.property)
  unfold Outline.before at h
  rw [P.left] at h
  have t : D.s = 1 ∨ D.s = -1 := by
    have z : (D.s-1)*(D.s+1) = 0 := by nlinarith [D.sign]
    rcases mul_eq_zero.mp z with e|e
    · exact .inl (by linarith)
    · exact .inr (by linarith)
  rcases t with t|t
  · rw [t,one_mul,one_mul]
    by_contra! f
    have u := D.nonnegative_turn vj vi
      (fun e => ja (Subtype.ext (e.trans P.left.symm)))
      (fun e => jb (Subtype.ext (e.trans P.right.symm))) f
    rw [t,one_mul,Boundary.flip] at u
    linarith only [h,u]
  · rw [t,neg_one_mul,neg_one_mul,neg_lt_neg_iff]
    by_contra! f
    have u := D.nonnegative_turn vi vj
      (fun e => ia (Subtype.ext (e.trans P.left.symm)))
      (fun e => ib (Subtype.ext (e.trans P.right.symm))) f
    rw [t,neg_one_mul] at u
    linarith only [h,u]

theorem signed_order {i j : P.poly.Vertex} (ia : i ≠ P.edge) (ib : i ≠ P.poly.next P.edge)
    (ja : j ≠ P.edge) (jb : j ≠ P.poly.next P.edge) :
    P.poly.before P.edge i j ↔ D.s * i.val.1 < D.s * j.val.1 := by
  refine ⟨P.signed_lt ia ib ja jb,fun h => ?_⟩
  have ne : i ≠ j := fun e => h.ne (congrArg (fun v : P.poly.Vertex => D.s * v.val.1) e)
  exact (P.poly.tot _ _ _ ia ja ne).resolve_right fun e =>
    (P.signed_lt ja jb ia ib e).not_ge h.le

#print axioms signed_order
end Polygon
end FreeNet.Distributed.Twelve.Strip
