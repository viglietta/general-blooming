import DividerModel
import DividerPoseBoard
import KinematicWhole

noncomputable section
namespace FreeNet.Distributed.Twelve.Front
open SaddleKin SaddleMount
open scoped Classical
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512

variable {r D₀ q : ℝ} {n : ℕ} {I : SingleCut.Instance n}
variable {d : Side} {R : Rail r}

def tilt (R : Rail r) := 2*r^20*R.i
def center (R : Rail r) := -(1/r^40)*R.u
def axis (d : Side) (R : Rail r) := d.axis (r^10) R.A
def hinge (d : Side) (R : Rail r) := d.hinge (1/r^3) (r^10) R.I R.A
def rate (d : Side) (R : Rail r) := d.rate (tilt R) (r^10) R.A
def gap (d : Side) (R : Rail r) := d.factor (tilt R) (r^10) R.A
def flat (d : Side) (R : Rail r) := firstFlat (axis d R) (rate d R)
def depth (r : ℝ) := Q (1/r^3) (r^10)
def lift (d : Side) (R : Rail r) (x : SaddlePolygon.Point) : V :=
  match d with
  | .left => DividerPose.leftRef r R.i R.A x.1 x.2
  | .right => DividerPose.rightRef r R.i R.A x.1 x.2
def rotate (d : Side) (R : Rail r) := turn (axis d R) (hinge d R 0)
def move (d : Side) (R : Rail r) (q : ℝ) (x : SaddlePolygon.Point) :=
  rotate d R q (lift d R x)
def five (r : ℝ) := r^27*5/2

structure Sound (d : Side) (R : Rail r) : Prop extends Pair.Small r where
  positive : 1 ≤ R.i
  posI : 0 < R.I
  direction : 0 ≤ R.A
  orientation : R.s = d.base 1
  base : R.I = intercept R.i (tilt R) (d.base (1/r^3)) (r^10)

theorem rail_sound {N : ℕ} (S : Twelve.Space r N) (d : Side)
    {s : ℝ} (sign : s*s = 1) (sg : s = d.base 1) (i : ℕ) (a : 1 ≤ i) (b : i ≤ N) :
    Sound d (S.rail sign i a b) := by
  let C := S.chain (by omega : 0 < N) sign
  have h : i-1 ≤ C.n := by change i-1 ≤ N-1; omega
  refine ⟨S.toSmall,by change (1:ℝ) ≤ i; exact_mod_cast a,(C.intercept_bound h).1,
    div_nonneg (C.slope_bound h).1 (one_div_nonneg.mpr (pow_nonneg S.pos.le _)),sg,?_⟩
  have e : ((i-1:ℕ):ℝ)+1 = (i:ℝ) := by exact_mod_cast Nat.sub_add_cancel a
  change interceptAt r s (i-1) = intercept (i:ℝ) (2*r^20*(i:ℝ)) _ _
  unfold interceptAt
  rw [e,sg]
  cases d <;> simp [Side.base]

variable (Z : Scheme I) (S : Twelve.Scale I r D₀)

theorem soundL (l : Row I) : Sound .left ((Z.board S).row l) :=
  rail_sound S.left .left _ rfl _ (place_pos _ _) (place_le _ _)

theorem soundR (k : Col I) : Sound .right ((Z.board S).col k) :=
  rail_sound S.right .right _ rfl _ (place_pos _ _) (place_le _ _)

namespace Sound
variable (H : Sound d R)
include H

theorem plate : Plate (r^10) (tilt R) R.A := by
  have K := Bridge.scale H.toSmall
  have hi : 0 ≤ R.i := zero_le_one.trans H.positive
  have A := (abs_le.mp R.slope).2
  exact ⟨K.kpos,K.tiny,mul_nonneg K.lp.le hi,
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans R.row) K.lp.le).trans K.lc,
    H.direction,by linarith only [A,H.drop 39 10,pow_pos H.pos 39]⟩

theorem norm : 1 ≤ sq (axis d R) ∧ sq (axis d R) ≤ 1+r^10 := by
  have a := H.plate.axes
  cases d
  · exact a.1
  · exact a.2

theorem rate_bound : |rate d R| ≤ 2*r^10 := by
  cases d
  · exact H.plate.cBound
  · unfold rate Side.rate
    rw [abs_neg]
    exact H.plate.cBound

theorem error (q : ℝ) : |gap d R q - U (axis d R) q| ≤ 20*r^10 := by
  have a := H.plate.factors q
  cases d
  · exact a.1
  · exact a.2

theorem flat_bound : 1/2 ≤ gap d R (flat d R) := by
  have a := H.plate.flatLarge
  cases d
  · exact a.1
  · exact a.2

theorem interval (hr : 2*|q| ≤ r^10) :
    lowerFlat (axis d R) (rate d R) < q ∧ q < flat d R := by
  let v := axis d R
  let c := rate d R
  have K := Bridge.scale H.toSmall
  have ⟨h₁,h₂⟩ := H.norm
  have hc : |c| ≤ 2*r^10 := H.rate_bound
  have h₀ : 0 < sq v := lt_of_lt_of_le one_pos h₁
  have hsmall : |q| ≤ 1/100 := by linarith [K.tiny,K.kpos]
  have hsq : q^2 ≤ 1/100 := by nlinarith [abs_le.mp hsmall]
  have a : sq v * q^2 ≤ 2*(1/100) :=
    mul_le_mul (show sq v ≤ 2 from h₂.trans (by linarith [K.tiny])) hsq
      (sq_nonneg _) (by norm_num)
  have b : |c*q| ≤ 1*(1/100) := by
    rw [abs_mul]
    exact mul_le_mul (by linarith [K.tiny]) hsmall (abs_nonneg _) zero_le_one
  have z : 0 < ratio v c q := by
    unfold ratio C U B
    have hp := chart_pos v q
    field_simp
    linarith [(abs_le.mp b).1]
  rw [split_ratio h₀] at z
  rw [lt_div_iff₀ (chart_pos v q),zero_mul] at z
  have e := pos_of_mul_pos_left z h₀.le
  rcases (mul_pos_iff.mp e) with h | h
  · exact ⟨sub_pos.mp h.1,sub_pos.mp h.2⟩
  · exfalso
    linarith [h.1,h.2,(flat_signs h₀ c).1,(flat_signs h₀ c).2]

theorem five_lt : five r < flat d R := by
  apply (H.interval _).2
  rw [five, ← Bridge.chart_eq H.toSmall]
  exact Side.chart_bound (Bridge.scale H.toSmall) (by norm_num)

end Sound

theorem pinned (d : Side) (R : Rail r) (q t : ℝ) :
    rotate d R q (hinge d R t) = hinge d R t := by
  cases d
  · exact left_fixed _ _ _ _ _ _ _
  · exact right_fixed _ _ _ _ _ _ _

theorem rigid (d : Side) (R : Rail r) (q : ℝ) (x y : SaddlePolygon.Point) :
    sq (sub (move d R q x) (move d R q y)) = sq (sub (lift d R x) (lift d R y)) :=
  SaddleKin.isometry _ _ _ _ _

theorem continuous_move (d : Side) (R : Rail r) (x : SaddlePolygon.Point) :
    Continuous (fun q => coords (move d R q x)) :=
  Continuous.prodMk (continuous_turn _ _ _ _ (.inl rfl))
    (Continuous.prodMk (continuous_turn _ _ _ _ (.inr (.inl rfl)))
      (continuous_turn _ _ _ _ (.inr (.inr rfl))))
end FreeNet.Distributed.Twelve.Front
