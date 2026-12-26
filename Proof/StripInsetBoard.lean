import StripInsetBounds

noncomputable section
namespace FreeNet.Distributed.Twelve.Strip
open SaddleMount SaddleMount.GuardChord SaddleMount.DividerSingleton SaddlePolygon
open scoped Classical

variable {J : Type} {r : ℝ} (D : Strip r J)

open SaddlePolygon.Boundary
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512


theorem room {w : Point} (a : D.admissible w)
    (b : w ≠ D.joint (1/2)) (c : w ≠ D.joint (-(1/2))) :
    100*r^41*(4*GuardChord.reach r) ≤
      |Inset.wedge (D.joint (-(1/2))-D.joint (1/2)) (w-D.joint (1/2))| := by
  rcases a with e|e|⟨j,hj,x,l,u,rfl⟩
  · exact (b e).elim
  · exact (c e).elim
  have h := D.forward_margin l u hj
  have hr := D.small.pos
  apply le_trans _ (le_abs_self _)
  rw [show Inset.wedge (D.joint (-(1/2))-D.joint (1/2)) (D.dot j x-D.joint (1/2)) =
    (attachment r D.s D.I D.A x).2 - (D.dot j x).2 by
      simp [Inset.wedge,joint,attachment,SaddleKin.line,dot,Line.graph]; ring]
  rw [show 100*r^41*(4*GuardChord.reach r) = 400*r by unfold GuardChord.reach; field_simp;ring]
  linarith only [h,D.small.tiny]

variable {D}
theorem Polygon.inset_disk (K : D.Polygon) {T : Set Point} (cv : Convex ℝ T)
    (matchV : ∀ x ∈ K.poly.verts, ∃ y ∈ T, ‖x-y‖ < r^141) :
    ∃ z, Metric.ball z (r^41) ⊆ T ∧ ‖z‖ ≤ 18*GuardChord.reach r ∧
      ∀ x ∈ convexHull ℝ (K.G : Set Point), Inset.contract z (r^100) x ∈ interior T := by
  let P := K.poly
  let i := K.edge
  let w := (P.prev i).val
  have b : w ≠ D.joint (1/2) := by
    rw [← K.left]
    exact fun e => (P.edge_prev i).diff (Subtype.ext e)
  have c : w ≠ D.joint (-(1/2)) := by
    rw [← K.right]
    exact fun e => P.distinct i (Subtype.ext e)
  have a : w ∈ P.verts := (P.prev i).property
  have A : D.joint (1/2) ∈ P.verts := K.left ▸ i.property
  have B : D.joint (-(1/2)) ∈ P.verts := K.right ▸ (P.next i).property
  have s {x : Point} (e : x ∈ P.verts) : ‖x‖ ≤ 2*GuardChord.reach r :=
    D.size (K.original _ (K.subset e))
  have t {x : Point} (e : x ∈ P.verts) : ‖x-D.joint (1/2)‖ ≤ 4*GuardChord.reach r := by
    linarith only [norm_sub_le x (D.joint (1/2)),s e,s A]
  have hr := D.small.pos
  have hf : r^100 ≤ 1 := by linarith only [D.small.drop 100 0]
  have hc : r^41 ≤ 4*GuardChord.reach r := by linarith only [D.small.drop 41 0,reach_big D.small]
  have mm : ∀ x ∈ (P.verts : Set Point), ∃ y ∈ T, ‖x-y‖ < r^100*r^41 := by
    rw [← pow_add]
    exact matchV
  obtain ⟨z,hz,bd,work⟩ := Inset.robust_disk cv (S:=(P.verts : Set Point)) A B a
    (pow_pos hr 100) hf (pow_pos hr 41) hc (t B) (t a) (D.room (K.original _ (K.subset a)) b c) mm
  rw [P.hull] at work
  exact ⟨z,hz,by linarith only [bd,s A,norm_sub_norm_le z (D.joint (1/2))],work⟩

theorem Polygon.inset (K : D.Polygon) {T : Set Point} (cv : Convex ℝ T)
    (matchV : ∀ x ∈ K.poly.verts, ∃ y ∈ T, ‖x-y‖ < r^141) :
    ∃ z ∈ T, ‖z‖ ≤ 18*GuardChord.reach r ∧
      ∀ x ∈ convexHull ℝ (K.G : Set Point), Inset.contract z (r^100) x ∈ interior T := by
  obtain ⟨z,hz,k⟩ := K.inset_disk cv matchV
  exact ⟨z,hz (Metric.mem_ball_self (pow_pos D.small.pos 41)),k⟩

end FreeNet.Distributed.Twelve.Strip
end
