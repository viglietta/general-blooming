import DividerPoseSafePanel

noncomputable section
namespace FreeNet.Distributed.Twelve.Front
open SaddleKin SaddleMount
open scoped Classical
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512

variable {r D₀ q : ℝ} {n : ℕ} {I : SingleCut.Instance n}
variable {d : Side} {R : Rail r} {x : SaddlePolygon.Point}

theorem plane (d : Side) (R : Rail r) (x : SaddlePolygon.Point) :
    d.plane R.i (tilt R) (r^10) R.A (lift d R x) := by
  cases d <;> rfl

theorem along (d : Side) (R : Rail r) (x : SaddlePolygon.Point) :
    d.Y (lift d R x) = x.1 ∧ (lift d R x).z = x.2 := by
  cases d <;> exact ⟨rfl,rfl⟩

theorem hinge_q (d : Side) (R : Rail r) (t : ℝ) :
    depth r (hinge d R t) = 0 := by
  cases d <;> simp [depth,Q,hinge,Side.hinge,leftH,rightH]

theorem hinge_xy (d : Side) (R : Rail r) (t : ℝ) :
    d.X (hinge d R t) = line R.I R.A t ∧ d.Y (hinge d R t) = t := by
  cases d <;> exact ⟨rfl,rfl⟩

theorem blend (d : Side) (R : Rail r) (x y : SaddlePolygon.Point) (a b : ℝ)
    (e : a+b=1) :
    lift d R (a • x + b • y) = add (sm a (lift d R x)) (sm b (lift d R y)) := by
  cases d <;> ext <;> simp only [lift,DividerPose.leftRef,DividerPose.rightRef,
    Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,add,sm]
  all_goals linarith only [congrArg (· * R.i) e]

namespace Sound
variable (H : Sound d R)
include H

theorem joint (t : ℝ) :
    lift d R (GuardChord.attachment r R.s R.I R.A t) = hinge d R t := by
  have e := H.plate.dpos.ne'
  rw [H.orientation]
  unfold hinge
  rw [H.base]
  cases d
  · let I := intercept R.i (tilt R) (1/r^3) (r^10)
    let p := leftH (1/r^3) (r^10) I R.A t
    have h : leftPlane R.i (tilt R) (r^10) R.A p :=
      ((left_axis (M:=1/r^3) e).mpr rfl).1
    rw [show Side.left.base 1 = 1 by rfl,GuardChord.attachment_left]
    change V.mk (R.i + alpha (tilt R) (r^10) R.A*p.y + tilt R*p.z) p.y p.z = p
    rw [← h]
  · let I := intercept R.i (tilt R) (-(1/r^3)) (r^10)
    let p := rightH (1/r^3) (r^10) I R.A t
    have h : rightPlane R.i (tilt R) (r^10) R.A p :=
      ((right_axis (M:=1/r^3) e).mpr rfl).1
    rw [show Side.right.base 1 = -1 by rfl,GuardChord.attachment_right]
    change V.mk p.x (R.i + alpha (tilt R) (r^10) R.A*p.x - tilt R*p.z) p.z = p
    rw [← h]

theorem split (hx : x ∈ Panel R) :
    ∃ (c t : ℝ) (y : SaddlePolygon.Point), 0 ≤ c ∧ c ≤ 1 ∧ |t-center R| ≤ 1/2 ∧
      y ∈ Body r ∧ lift d R x = add (sm (1-c) (hinge d R t)) (sm c (lift d R y)) := by
  obtain ⟨_,⟨t,ht,rfl⟩,y,hy,a,b,ha,hb,e,rfl⟩ := hx
  refine ⟨b,t,y,hb,by linarith,ht,hy,?_⟩
  rw [blend _ _ _ _ a b e,H.joint,show 1-b=a by linarith]

theorem core_depth (hx : x ∈ Body r) :
    |depth r (lift d R x) - 1/r^3| ≤ 2*r^6 := by
  let p := lift d R x
  have K := Bridge.scale H.toSmall
  have ht := H.plate.tilt
  have hn : 0 < 1/r := npos K
  have hy : |d.Y p| ≤ 1/r := by rw [show d.Y p=x.1 from (along d R x).1]; exact hx.1
  have hz : |p.z| ≤ r^6 := by rw [show p.z=x.2 from (along d R x).2]; exact hx.2
  have dp : d.plane R.i (tilt R) (r^10) R.A p := plane d R x
  have h : |d.X p| ≤ 6*(1/r) := by
    have a : |alpha (tilt R) (r^10) R.A * d.Y p| ≤ 1/r := by
      rw [abs_mul,abs_of_nonneg ht.1]
      exact (mul_le_mul (show alpha (tilt R) (r^10) R.A ≤ 1 by linarith [ht.2,K.tiny])
        hy (abs_nonneg _) zero_le_one).trans (by simp)
    have b : |tilt R*p.z| ≤ 1/r := by
      rw [abs_mul,abs_of_nonneg H.plate.a₀]
      have e : r^6 ≤ 1/r^3 := by linarith [K.err,K.small]
      apply (mul_le_mul (show tilt R ≤ r^10 by linarith [H.plate.a₁,K.kpos])
        (hz.trans e) (abs_nonneg _) K.kpos.le).trans
      linarith [K.move,mul_nonneg K.kpos.le (K.err.trans e)]
    cases d <;> simp only [Side.X,Side.Y,Side.plane,leftPlane,rightPlane] at dp a ⊢ <;>
      rw [abs_le] <;> constructor <;> linarith only [dp,abs_le.mp a,abs_le.mp b,abs_le.mp R.row,hn]
  have e : |p.x-p.y| ≤ 7*(1/r) := by
    cases d <;> simp only [Side.X,Side.Y] at h hy <;> rw [abs_le] <;>
      constructor <;> linarith only [abs_le.mp h,abs_le.mp hy]
  have g : |r^10*(p.x-p.y)| ≤ r^6 := by
    rw [abs_mul,abs_of_pos K.kpos]
    linarith only [mul_le_mul_of_nonneg_left e K.kpos.le,Bridge.core_budget H.toSmall]
  change |Q _ _ p - _| ≤ _
  unfold Q
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp g,abs_le.mp hz]

theorem kinematics (x : SaddlePolygon.Point) (q : ℝ) :
    d.X (move d R q x) - line R.I R.A (d.Y (move d R q x)) =
      depth r (lift d R x) * gap d R q ∧
    depth r (move d R q x) = depth r (lift d R x) * ratio (axis d R) (rate d R) q := by
  have h := H.plate.dpos.ne'
  have hp := plane d R x
  unfold move rotate hinge
  rw [H.base]
  cases d
  · exact ⟨gap_left h hp _ _ _,height_left h hp _ _ _⟩
  · exact ⟨gap_right h hp _ _ _,height_right h hp _ _ _⟩

theorem core_shift (hx : x ∈ Body r) (q : ℝ) : |d.Y (move d R q x)| ≤ 2*(1/r) := by
  have K := Bridge.scale H.toSmall
  have p := H.plate
  have hn : |-alpha (tilt R) (r^10) R.A| ≤ r^10 := by
    rw [abs_neg,abs_of_nonneg p.tilt.1]
    exact p.tilt.2
  have hu := (motion_bounds H.norm.1 q).1
  have hb := B_bound H.norm.1 q
  have h₂ := H.core_depth hx
  have h₁ : |d.Y (lift d R x)| ≤ 1/r := by rw [(along _ _ _).1]; exact hx.1
  have h₀ := plane d R x
  unfold move rotate hinge
  rw [H.base]
  cases d
  · change |(turn (leftD (r^10) _) (leftH _ _ (intercept R.i (tilt R) (1/r^3) (r^10)) _ _)
      _ _).y| ≤ _
    rw [left_turn p.dpos.ne' h₀]
    exact SaddleKin.core_shift K p h₂ hu hb hn p.transverse.1 h₁
  · change |(turn (rightD (r^10) _) (rightH _ _ (intercept R.i (tilt R) (-(1/r^3)) (r^10)) _ _)
      _ _).x| ≤ _
    rw [right_turn p.dpos.ne' h₀]
    exact SaddleKin.core_shift K p h₂ hu hb hn p.transverse.2 h₁

theorem projection (hx : x ∈ Panel R) (q : ℝ) :
    Projected (1/r) (1/r^3) (r^6) (center R) (d.Y (move d R q x)) (depth r (lift d R x)) := by
  obtain ⟨c,t,y,hc,hc',ht,hy,h⟩ := H.split hx
  refine ⟨c,t,_,_,hc,hc',ht,H.core_shift hy q,H.core_depth hy,?_,?_⟩
  · have mv := interpolate_turn _ _ (lift d R y) _ _ c (pinned d R q t)
    unfold move rotate
    rw [h,mv,(d.mix _ _ _).2,(hinge_xy _ _ _).2]
  · rw [h]
    exact interpolate_Q _ _ _ (hinge_q d R t)

theorem shallow (hx : x ∈ Panel R) :
    0 ≤ depth r (lift d R x) ∧ depth r (lift d R x) ≤ 3*(1/r^3)/2 := by
  obtain ⟨c,t,y,hc,hc',ht,hy,h⟩ := H.split hx
  have K := Bridge.scale H.toSmall
  have eq := interpolate_Q (lift d R y) _ c (hinge_q d R t)
  rw [h]
  change 0 ≤ Q _ _ _ ∧ Q _ _ _ ≤ _
  rw [eq]
  have dep := abs_le.mp (H.core_depth hy)
  have lo : 0 ≤ depth r (lift d R y) := by linarith only [K.err, K.small,dep]
  exact ⟨mul_nonneg hc lo, (mul_le_of_le_one_left lo hc').trans
    (by linarith only [dep,K.small])⟩

end Sound
end FreeNet.Distributed.Twelve.Front
