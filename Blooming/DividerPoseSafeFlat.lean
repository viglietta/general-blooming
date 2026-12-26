import DividerPoseSafeCore

noncomputable section
namespace FreeNet.Distributed.Twelve.Front
open SaddleKin SaddleMount
open scoped Classical
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512

variable {r D₀ q : ℝ} {n : ℕ} {I : SingleCut.Instance n}
variable {d : Side} {R : Rail r} {x : SaddlePolygon.Point}

namespace Sound
variable (H : Sound d R)
include H

theorem hinge_neg {t : ℝ} (ht : |t-center R| ≤ 1/2) : t < 0 := by
  have K := Bridge.scale H.toSmall
  have T : 0 < 1/r^40 := by linarith only [K.tall,K.big]
  unfold center at ht
  linarith only [abs_le.mp ht,mul_le_mul_of_nonneg_left R.lo T.le,K.tall,K.big]

theorem hinge_out {t : ℝ} (ht : |t-center R| ≤ 1/2) :
    d.Y (hinge d R t) < d.X (hinge d R t) := by
  rw [(hinge_xy _ _ _).1,(hinge_xy _ _ _).2]
  have a : R.A ≤ 1 := by linarith [H.plate.A₁,H.plate.small]
  unfold line
  linarith only [mul_le_mul_of_nonpos_right a (H.hinge_neg ht).le,H.posI]

theorem root_clear (hx : x ∈ Panel R)
    (lo : lowerFlat (axis d R) (rate d R) < q) (hi : q < flat d R) :
    0 < depth r (move d R q x) ∨
    ∃ t, |t-center R| ≤ 1/2 ∧ move d R q x = hinge d R t := by
  obtain ⟨c,t,y,hc,_,ht,hy,e⟩ := H.split hx
  rcases hc.eq_or_lt with z|p
  · subst c
    refine .inr ⟨t,ht,?_⟩
    have h : lift d R x = hinge d R t := by rw [e]; ext <;> simp [add,sm]
    rw [move,h,pinned]
  left
  rw [(H.kinematics x q).2,e]
  have K := Bridge.scale H.toSmall
  have pos : 0 < depth r (lift d R y) :=
    by linarith only [(abs_le.mp (H.core_depth hy)).1,K.small,K.deep,K.big]
  have h : depth r (add (sm (1-c) (hinge d R t)) (sm c (lift d R y))) =
      c * depth r (lift d R y) := interpolate_Q _ _ c (hinge_q d R t)
  rw [h]
  exact mul_pos (mul_pos p pos) (stays_above (one_pos.trans_le H.norm.1) lo hi)

theorem coplanar (x : SaddlePolygon.Point) :
    depth r (move d R (flat d R) x) = 0 := by
  rw [(H.kinematics _ _).2,flat,ends_flat (one_pos.trans_le H.norm.1),mul_zero]

theorem flat_out (hx : x ∈ Panel R) :
    d.Y (move d R (flat d R) x) < d.X (move d R (flat d R) x) := by
  have K := Bridge.scale H.toSmall
  obtain ⟨c,t,y,hc,hc',ht,hy,e⟩ := H.split hx
  have hq : (1/r^3)/2 ≤ depth r (lift d R y) := by
    linarith only [K.small,(abs_le.mp (H.core_depth hy)).1]
  have g := mul_le_mul hq H.flat_bound (by norm_num)
    (by linarith only [hq,K.deep,K.big] : 0 ≤ depth r (lift d R y))
  let z := move d R (flat d R) y
  have front : d.Y z < d.X z := by
    have a := abs_le.mp (H.core_shift hy (flat d R))
    have b := mul_le_mul_of_nonneg_left a.1 H.direction
    have f := (H.kinematics y (flat d R)).1
    have c := mul_le_mul_of_nonneg_right (show R.A ≤ 1 by linarith [H.plate.A₁,K.tiny])
      (npos K).le
    unfold line at f
    unfold z
    linarith only [K.big,K.deep,a.2,b,c,f,H.posI,g]
  have mv := interpolate_turn _ _ (lift d R y) _ _ c (pinned d R (flat d R) t)
  change rotate d R (flat d R) _ = add _ (sm c z) at mv
  rw [move,e,mv,(d.mix _ _ _).1,(d.mix _ _ _).2]
  rcases hc.eq_or_lt with eq | gt
  · subst c; simpa using H.hinge_out ht
  · exact add_lt_add_of_le_of_lt
      (mul_le_mul_of_nonneg_left (H.hinge_out ht).le (sub_nonneg.mpr hc'))
      (mul_lt_mul_of_pos_left front gt)

theorem root_out (hx : x ∈ Panel R) (lo : lowerFlat (axis d R) (rate d R) < q)
    (hi : q ≤ flat d R) (e : depth r (move d R q x) = 0) :
    d.Y (move d R q x) < d.X (move d R q x) := by
  rcases hi.eq_or_lt with endp|openp
  · subst q; exact H.flat_out hx
  rcases H.root_clear hx lo openp with p|⟨t,ht,h⟩
  · exact (p.ne' e).elim
  rw [h]
  exact H.hinge_out ht

end Sound
end FreeNet.Distributed.Twelve.Front
