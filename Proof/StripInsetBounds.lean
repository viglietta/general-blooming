import StripInsetRadius

noncomputable section
namespace FreeNet.Distributed.Twelve.Strip
open SaddleMount SaddleMount.GuardChord SaddleMount.DividerSingleton SaddlePolygon
open scoped Classical

variable {J : Type} {r : ℝ} (D : Strip r J)

open SaddlePolygon.Boundary
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 512

theorem forward_margin {j : J} {x} (a : D.l j ≤ x) (b : x ≤ D.b j) (hj : j ∈ D.active) :
    (D.dot j x).2 + 1/2 ≤ (attachment r D.s D.I D.A x).2 := by
  have pr := D.small.pos
  have k := pow_pos pr 10
  have p : |D.s| ≤ 1 := by nlinarith [D.sign,sq_abs D.s,abs_nonneg D.s]
  have dx := D.in_range a b
  have xi : |x| ≤ 2/r := by
    have t : 1 ≤ 1/r := (le_div_iff₀ pr).mpr (by linarith [D.small.tiny])
    rw [show (2:ℝ)/r = 2*(1/r) by ring,abs_le]
    constructor <;> linarith only [abs_le.mp (D.site_abs j),abs_le.mp dx,t,D.small.drop 24 0]
  have az := Pair.abs_prod D.slope xi
  rw [show 2*r^39*(2/r) = 4*r^38 by
    field_simp
    ring] at az
  have tr : |SaddleKin.line D.I D.A x - x| ≤ 5/r := by
    have t : 1 ≤ 1/r := (le_div_iff₀ pr).mpr (by linarith [D.small.tiny])
    rw [show (5:ℝ)/r = 2/r+2/r+1/r by ring,SaddleKin.line,abs_le]
    constructor <;> linarith only [abs_le.mp xi,abs_le.mp D.intercept,abs_le.mp az,
      t,D.small.drop 38 0]
  have tt := Pair.abs_prod (Pair.abs_prod p (abs_of_pos k).le) tr
  rw [show 1*r^10*(5/r) = 5*r^9 by field_simp] at tt
  have hz := Pair.abs_prod p (D.sample_height a b hj)
  have big : 1 ≤ 1/r^3 := (le_div_iff₀ (pow_pos pr 3)).mpr (by linarith [D.small.drop 3 0])
  unfold dot Line.graph attachment
  dsimp only
  linarith only [abs_le.mp hz,abs_le.mp tt,big,D.small.drop 9 0,D.small.drop 18 0]

theorem sample_norm {j : J} {x} (a : D.l j ≤ x) (b : x ≤ D.b j) (hj : j ∈ D.active) :
    ‖D.dot j x‖ ≤ 2*GuardChord.reach r := by
  have e := sample_bounds D.small (D.first j) (D.last j) (abs_le.mp (D.bands j).1).1 (D.bands j).2
  have p : |D.s| ≤ 1 := by nlinarith [D.sign,sq_abs D.s,abs_nonneg D.s]
  have hz := Pair.abs_prod p (D.sample_height a b hj)
  simp only [dot,Line.graph,Prod.norm_def,Real.norm_eq_abs,max_le_iff]
  constructor
  · rw [abs_le]
    change GuardChord.left r (D.site j) (D.band j).lo ≤ x at a
    change x ≤ GuardChord.right r (D.site j) (D.band j).hi at b
    constructor <;> linarith only [a,b,e,reach_big D.small]
  · linarith only [hz,D.small.drop 18 0,reach_big D.small]

theorem hinge_norm {t : ℝ} (h : |t| ≤ 1/2) : ‖D.joint t‖ ≤ 2*GuardChord.reach r := by
  have e := attachment_range D.small D.lo D.hi h
  let v := -GuardChord.reach r*D.u+t
  have hv : |v| ≤ 2*GuardChord.reach r := by
    unfold v
    rw [abs_le]
    constructor <;> linarith only [e,reach_big D.small]
  have m := reach_big D.small
  have mr : 0 ≤ GuardChord.reach r := by linarith
  have hA : |D.A| ≤ 1 := by linarith only [D.slope,D.small.drop 39 0]
  have az := Pair.abs_prod hA hv
  have tr : |SaddleKin.line D.I D.A v-v| ≤ 5*GuardChord.reach r := by
    have di := D.intercept
    rw [show 2/r = 2*(1/r) by ring] at di
    rw [SaddleKin.line,abs_le]
    constructor <;> linarith only [abs_le.mp az,abs_le.mp hv,abs_le.mp di,
      site_small D.small,m]
  have k := pow_pos D.small.pos 10
  have p : |D.s| ≤ 1 := by nlinarith [D.sign,sq_abs D.s,abs_nonneg D.s]
  have hz := Pair.abs_prod (Pair.abs_prod p (abs_of_pos k).le) tr
  simp only [joint,attachment,Prod.norm_def,Real.norm_eq_abs,max_le_iff]
  refine ⟨hv,?_⟩
  have upper := mul_le_mul_of_nonneg_right (D.small.drop 10 0) mr
  have pos := mul_nonneg k.le mr
  have big : 0 ≤ 1/r^3 := by have := D.small.pos; positivity
  change |1/r^3+D.s*r^10*(SaddleKin.line D.I D.A v-v)| ≤ _
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hz,upper,height_small D.small,pos,big,m]

theorem size {x : Point} (a : D.admissible x) : ‖x‖ ≤ 2*GuardChord.reach r := by
  rcases a with rfl|rfl|⟨j,hj,t,l,b,rfl⟩
  · exact D.hinge_norm (by norm_num)
  · exact D.hinge_norm (by norm_num)
  · exact D.sample_norm l b hj

end FreeNet.Distributed.Twelve.Strip
end
