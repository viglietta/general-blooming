import SolverBookBar

noncomputable section
namespace FreeNet.Distributed.Twelve.Front.Sound
open SaddleKin SaddleMount
set_option maxHeartbeats 550000

variable {r : ℝ} {d : Side} {R : Rail r} {x : SaddlePolygon.Point}
    (H : Sound d R)
include H

theorem core_width (hx : x ∈ Body r) : |d.X (lift d R x)| ≤ 6/r := by
  let p := lift d R x
  have K := Bridge.scale H.toSmall
  have ht := H.plate.tilt
  have hn : 0 < 1/r := npos K
  have hy : |d.Y p| ≤ 1/r := by rw [show d.Y p=x.1 from (along d R x).1]; exact hx.1
  have hz : |p.z| ≤ r^6 := by rw [show p.z=x.2 from (along d R x).2]; exact hx.2
  have dp : d.plane R.i (tilt R) (r^10) R.A p := plane d R x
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
  change |d.X p| ≤ _
  rw [show (6:ℝ)/r=6*(1/r) by ring]
  cases d <;> simp only [Side.X,Side.Y,Side.plane,leftPlane,rightPlane] at dp a ⊢ <;>
    rw [abs_le] <;> constructor <;> linarith only [dp,abs_le.mp a,abs_le.mp b,abs_le.mp R.row,hn]

theorem panel_width (hx : x ∈ Panel R) :
    |d.X (lift d R x)| ≤ 6/r ∧ x.1 ≤ 1/r := by
  obtain ⟨c,t,y,hc,hc',ht,hy,e⟩ := H.split hx
  have a : |t| ≤ 11/10*GuardChord.reach r := by
    have f := GuardChord.attachment_range H.toSmall R.lo R.hi ht
    change -(11/10)*GuardChord.reach r ≤ center R+(t-center R) ∧
      center R+(t-center R) ≤ -(9/10)*GuardChord.reach r at f
    rw [abs_le]
    constructor <;> linarith only [f,GuardChord.reach_big H.toSmall]
  have w := Strip.span R H.pos a
  have u := H.core_width hy
  have pos : 0 < 1/r := one_div_pos.mpr H.pos
  rw [← (along d R x).1,e,(d.mix _ _ _).1,(d.mix _ _ _).2,
    (hinge_xy d R t).1,(hinge_xy d R t).2,(along d R y).1]
  exact ⟨Pair.blend_abs w u (sub_nonneg.mpr hc') hc (by ring),
    Pair.blend_le ((H.hinge_neg ht).le.trans pos.le) (abs_le.mp hy.1).2
      (sub_nonneg.mpr hc') hc (by ring)⟩

#print axioms panel_width
end FreeNet.Distributed.Twelve.Front.Sound
