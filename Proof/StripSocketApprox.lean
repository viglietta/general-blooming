import StripSocketBudget

noncomputable section
namespace PairedInteger.Strip.Socket
open SaddleMount ExplicitNormal EffectivePlane TrianglePair.Approx TrianglePair.Approx.Quant
open SaddleMount.Strip (value)
open SaddleMount.Strip.Source (normalBits rootPlane tangentPlane offset_accurate)
set_option maxHeartbeats 250000

variable {m k j : ℕ} {a b n y z : Plane} {p x : Vec}

structure Near (k : ℕ) (a y : Plane) : Prop where
  unit : dot y.1 y.1 = 1
  axis : err (lift y.1) (normal a) ≤ step k^2
  offset : |(y.2:ℝ) - weight a*(a.2:ℝ)| ≤ step k

theorem Near.mono (h : Near k a y) (w : j ≤ k) : Near j a y :=
  ⟨h.unit,h.axis.trans (step2_down w),h.offset.trans (step_down w)⟩

theorem fixed (ha : a.1 ≠ 0) (p₀ : value p a = 0) (hp : within m p) (h : m ≤ k) :
    Near (normalBits k+4) a (rootPlane a k) := by
  let b := normalBits k+4
  have v := normalized ha
  have s := (weight_pos ha).le
  have g := guard_bits b
  have t := quantize_error (b+4) s v
  have q := free_error v t (by linarith only [g.1,sq_nonneg (step (b+4))])
  refine ⟨q.1,?_,offset_accurate v s ?_ _⟩
  · change err (lift (free (quantize a.1 (b+4)))) (normal a) ≤ step b^2
    linarith only [q.2,g.2,sq_nonneg (step (b+4))]
  · rw [←plane_point p₀]
    exact (point_bound hp v).trans (pow_le_pow_right₀ (by norm_num) h)

theorem tangent_fixed (ha : Near (normalBits k+4) a y) (hn : n.1 ≠ 0)
    (hperp : dot a.1 n.1 = 0) (p₀ : value p n = 0) (hp : within m p) (h : m ≤ k) :
    Near (normalBits k) n (tangentPlane y n k) ∧ dot (tangentPlane y n k).1 y.1 = 0 := by
  let b := normalBits k
  have v := normalized hn
  have s := (weight_pos hn).le
  have g := guard_bits b
  have t := quantize_error (b+4) s v
  have z : inner (normal a) (normal n) = 0 := by
    have e : inner (normal a) (normal n) = weight a * weight n * (dot a.1 n.1:ℝ) := by
      rw [←lift_dot]
      simp [normal,inner];ring
    rw [e,hperp,Rat.cast_zero,mul_zero]
  have ax := SaddleMount.Strip.axis ha.unit
  have rel : err (lift y.1) (normal a) ≤ step (b+4)^2 * len (lift y.1) := by
    rw [unit_lift ha.unit,mul_one]
    exact ha.axis
  have q := transmitted_error ax.1 (unit_ne ha.unit) ((dot_comm _ _).trans ax.2.2.2.1)
    v z rel t (by linarith only [g.1])
  refine ⟨⟨q.1,?_,offset_accurate v s ?_ _⟩,(dot_comm _ _).trans q.2.1⟩
  · exact q.2.2.trans (by linarith only [g.2])
  · rw [←plane_point p₀]
    exact (point_bound hp v).trans (pow_le_pow_right₀ (by norm_num) (by omega))

theorem perturb (hp : within m p) (h : Near (normalBits k) a y) (w : m ≤ k) :
    |inner (lift p) (lift y.1) - inner (lift p) (normal a)| ≤ step (k+1) := by
  have e : inner (lift p) (lift y.1) - inner (lift p) (normal a) =
      inner (lift p) (lift y.1-normal a) := by simp [inner];ring
  rw [e]
  have g := (cauchy_sq (lift p) (lift y.1-normal a)).trans
    (mul_le_mul hp h.axis (nonneg _) (sq_nonneg _))
  rw [←mul_pow] at g
  refine (sq_le_sq.mp g).trans ?_
  rw [abs_of_nonneg (mul_nonneg (by positivity) (step_pos _).le)]
  have v : m+(k+1) ≤ normalBits k := by unfold normalBits;omega
  refine (mul_le_mul_of_nonneg_left (step_down v) (show (0:ℝ) ≤ 2^m by positivity)).trans_eq ?_
  rw [step_split,←mul_assoc,step,mul_one_div,div_self (by positivity),one_mul]

theorem deviation (hp : within m p) (p₀ : value p a = 0)
    (h : Near (normalBits k) a y) (w : m ≤ k) :
    residual y (lift p)^2 ≤ step k^2 := by
  have z := perturb hp h w
  rw [plane_point p₀] at z
  have t := h.offset.trans (step_down (show k+1 ≤ normalBits k by unfold normalBits;omega))
  have r := abs_sub_le (inner (lift p) (lift y.1)) (weight a * (a.2:ℝ)) (y.2:ℝ)
  rw [abs_sub_comm (weight a * (a.2:ℝ))] at r
  have e : |residual y (lift p)| ≤ step k := by
    unfold EffectivePlane.residual
    rw [step_split,show step 1 = 1/2 by norm_num [step]] at z t
    linarith only [r,z,t]
  exact sq_le_sq.mpr (e.trans (le_abs_self _))

theorem Target.solve (v : Target a b n p x) (h : budget a b n p x ≤ m) (g : j+4*m+3 ≤ k) :
    let A := rootPlane a k
    let B := rootPlane b k
    let N := tangentPlane A n k
    Near (normalBits k) a A ∧ Near (normalBits k) b B ∧ Near (normalBits k) n N ∧
    dot N.1 A.1 = 0 ∧ det A B N ≠ 0 ∧ err (lift (meet A B N)) (lift p) ≤ step j^2 := by
  obtain ⟨ha,hb,hn⟩ := v.raw
  obtain ⟨t,_,hp,_⟩ := v.estimates h
  have w : m ≤ k := by omega
  have u := fixed ha v.foot hp w
  have f := u.mono (show normalBits k ≤ normalBits k + 4 by omega)
  have e := (fixed hb v.child hp w).mono (show normalBits k ≤ normalBits k + 4 by omega)
  obtain ⟨r,d⟩ := tangent_fixed u hn v.angle v.lateral hp w
  have s : j+4*m+3 ≤ normalBits k := by unfold normalBits;omega
  refine ⟨f,e,r,d,?_⟩
  exact meet_close (a:=rootPlane a k) (b:=rootPlane b k) (c:=tangentPlane (rootPlane a k) n k)
    (X:=lift p) f.unit e.unit r.unit (normalized hb) (normalized hn) t
    (f.mono s).axis (e.mono s).axis (r.mono s).axis
    ((deviation hp v.foot f w).trans (step2_down g))
    ((deviation hp v.child e w).trans (step2_down g))
    ((deviation hp v.lateral r w).trans (step2_down g))

#print axioms Target.solve
end PairedInteger.Strip.Socket
end
