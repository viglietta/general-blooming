import SolverBookRelease

noncomputable section
namespace TriangleTree.Book.Clear
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleKin SaddleMount
open FreeNet.Distributed.Twelve.Front (move flat five lift depth axis)
open scoped Classical
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 512

open FreeNet.Distributed.Twelve.Front (Panel Sound)
variable {r : ℝ} {R : Rail r} {d : Side} {x : SaddlePolygon.Point}

private theorem big (s : Pair.Small r) :
    1000 * (1/r) ≤ 1/r^40 ∧ 1000 * (1/r) ≤ 1/r^3 := by
  have u := s.pos
  constructor <;> field_simp
  · linarith only [s.drop 39 0,pow_pos u 39]
  linarith only [s.drop 2 0,pow_pos u 2]

theorem share_high (H : Sound d R) (p : x ∈ Panel R) (q : ℝ) :
    d.Y (move d R q x) ≤ 2*(1/r) := by
  obtain ⟨c,y,t,_,a,b,z,f,_,e,_⟩ := (H.projection p q).data
  have h := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr b) (H.hinge_neg z).le
  have h' := mul_le_mul_of_nonneg_left (abs_le.mp f).2 a
  have k := Bridge.scale H.toSmall
  linarith only [e,h,h',mul_le_mul_of_nonneg_right b (npos k).le]

theorem prior (H : Sound d R) (p : x ∈ Panel R) {q : ℝ} (l : 0 ≤ q) :
    -(4*(1/r)) ≤ d.X (move d R q x) - d.Y (move d R q x) := by
  have k := Bridge.scale H.toSmall
  have w : 0 ≤ U (axis d R) q := div_nonneg (by positivity) (chart_pos _ _).le
  have t := (H.kinematics x q).1
  have z : -(20*r^10) ≤ Front.gap d R q := by linarith only [w,abs_le.mp (H.error q)]
  have a := mul_le_mul_of_nonneg_left z (H.shallow p).1
  have b := mul_le_mul_of_nonpos_right (H.shallow p).2
    (neg_nonpos.mpr (show 0 ≤ 20*r^10 by positivity))
  have c := mul_le_mul_of_nonpos_left (share_high H p q)
    (show R.A-1 ≤ 0 by linarith only [H.plate.A₁,k.tiny])
  unfold line at t
  linarith only [k.move,t,H.posI,a,b,c,mul_nonneg H.direction (npos k).le,npos k]

theorem later (H : Sound d R) (p : x ∈ Panel R) :
    10*(1/r) ≤ d.X (move d R (flat d R) x) - d.Y (move d R (flat d R) x) := by
  let t := flat d R
  have k := Bridge.scale H.toSmall
  have h := (H.kinematics x t).1
  have b := mul_le_mul_of_nonneg_left H.flat_bound (H.shallow p).1
  have f : R.A ≤ 1/2 := by linarith only [H.plate.A₁,k.tiny]
  obtain ⟨c,j,y,z,hc,g,u,v,w,e,a⟩ := (H.projection p t).data
  have j₀ : j ≤ -(100*(1/r)) := by
    unfold Front.center at u
    linarith only [k.big,(big H.toSmall).1,abs_le.mp u,
      mul_le_mul_of_nonneg_left R.lo ((npos k).le.trans
        (show 1/r ≤ 1/r^40 by linarith only [k.big,(big H.toSmall).1]))]
  have i : 10*(1/r) ≤ (R.A-1)*j := by
    linarith only [j₀,npos k,mul_le_mul_of_nonpos_right f (H.hinge_neg u).le]
  have m : 10*(1/r) ≤ (R.A-1)*y + z*(1/2) := by
    linarith only [mul_le_mul_of_nonpos_left (abs_le.mp v).2
      (by linarith only [f] : R.A-1 ≤ 0),mul_nonneg H.direction (npos k).le,npos k,
      (abs_le.mp w).1,k.small,(big H.toSmall).2]
  unfold line at h
  change 10*(1/r) ≤ d.X (move d R t x) - d.Y (move d R t x)
  linarith only [h,b,H.posI,a,congrArg ((R.A-1) * ·) e,
    mul_le_mul_of_nonneg_left i (sub_nonneg.mpr g),mul_le_mul_of_nonneg_left m hc]

theorem Prepared.released_right_gap {L : Rail r} {b : Box} {y : SaddlePolygon.Point}
    (f : Prepared L R b x y) {t : ℝ} (u : five r ≤ t) :
    Front.Far r (move .left L (flat .left L) x) (move .right R t y) := by
  have pr := f.l.pos
  have m := later f.l f.left
  have n := prior f.h f.right ((show 0 ≤ five r by unfold five; positivity).trans u)
  simp only [Side.X,Side.Y] at m n
  rintro ⟨a,c,_⟩
  linarith only [m,n,abs_le.mp a,abs_le.mp c,(Bridge.scale f.l.toSmall).big,f.l.drop 47 0]

#print axioms Prepared.released_right_gap
end TriangleTree.Book.Clear
