import DividerBlade
import MountHull

noncomputable section
namespace FreeNet.Distributed.Twelve
open SaddleMount SaddleMount.GuardChord SaddlePolygon
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r : ℝ}

namespace Strip
variable {J : Type} (D : Strip r J)
def tangentAt (j : J) (x : ℝ) := D.h j + D.slopeAt j*(x-D.site j)
def cost (j : J) (x : ℝ) :=
  if j ∈ D.active then r^20/4 * (D.band j).dist (r^24) (x-D.site j) - r^44/32 else r^44

def Strong (j : J) (P : Point) :=
  D.cost j P.1 ≤ D.s*P.2 - D.tangentAt j P.1 ∧
  (j ∈ D.active → D.shift j ≤ D.s*P.2 - D.tangentAt j P.1)

theorem localCost {j : J} {x : ℝ} (a : D.l j ≤ x) (b : x ≤ D.b j) (hj : j ∈ D.active) :
    D.Strong j (D.dot j x) := by
  have pr := D.small.pos
  have d : (D.band j).dist (r^24) (x-D.site j) ≤ r^24/32 := by
    unfold l GuardChord.left at a
    unfold Strip.b GuardChord.right at b
    exact max_le (by positivity) (max_le (by linarith only [a]) (by linarith only [b]))
  have low : -(3/128)*r^44 ≤ D.shift j := by
    rcases D.offset j hj with h|⟨w,hw,_,e⟩
    · exact h.ge
    linarith only [hw,e,pow_pos pr 44]
  simp only [Strong,dot,chordAt,Line.graph,chord_at,← mul_assoc D.s D.s,D.sign,one_mul,
    tangentAt,add_sub_cancel_left,cost,ite_eq_left hj]
  refine ⟨?_,fun _ => le_rfl⟩
  linarith only [mul_le_mul_of_nonneg_left d (pow_pos pr 20).le,low]

theorem otherCost {j k : J} {x : ℝ} (ne : j ≠ k) (a : D.l k ≤ x) (b : x ≤ D.b k)
    (hk : k ∈ D.active) : D.Strong j (D.dot k x) := by
  have pr := D.small.pos
  have near := D.in_range a b
  have gap : 1 ≤ |D.site k-D.site j| := by
    rcases D.sep j k ne with l|l
    · linarith only [l,le_abs_self (D.site k-D.site j)]
    · linarith only [l,neg_le_abs (D.site k-D.site j)]
  let y := D.site k-D.site j
  have sy : |y| ≤ y^2 := by rw [← sq_abs]; nlinarith only [show 1 ≤ |y| from gap]
  have dd := D.small.drop 24 0
  have residual := Pair.abs_prod (le_refl |y|) near
  have ax : |x-D.site j-r^24*(D.band j).lo| ≤ |y|+9*r^24 := by
    have w := Pair.abs_prod (abs_of_pos (pow_pos pr 24)).le (D.bands j).1
    have id : x-D.site j = x-D.site k+y := by unfold y; ring
    apply abs_le.mpr
    constructor <;> linarith only [id,abs_le.mp near,abs_le.mp w,le_abs_self y,neg_le_abs y]
  have d := (Band.dist_le (pow_pos pr 24) (I:=D.band j)
    (x:=x-D.site j) ⟨le_rfl,(D.band j).ordered⟩).trans ax
  have g : 1 ≤ y^2 + 2*y*(x-D.site k) - |y|/4 + 1/3 := by
    linarith only [abs_le.mp residual,sy,show 1 ≤ |y| from gap,
      mul_le_mul_of_nonneg_left dd (abs_nonneg y)]
  have id : D.tangentAt k x - D.tangentAt j x =
      r^20*(y^2+2*y*(x-D.site k)) := by unfold y tangentAt h slopeAt; ring
  have t := mul_le_mul_of_nonneg_left g (pow_pos pr 20).le
  have z := mul_le_mul_of_nonneg_left d (pow_pos pr 20).le
  have u : r^44 ≤ D.tangentAt k x + D.shift k - D.tangentAt j x := by
    linarith only [id,t,abs_le.mp (D.small_shift hk),D.small.drop 44 20,
      mul_nonneg (pow_pos pr 20).le (abs_nonneg y),pow_pos pr 20]
  simp only [Strong,dot,chordAt,Line.graph,chord_at,← mul_assoc D.s D.s,D.sign,one_mul]
  change D.cost j x ≤ D.tangentAt k x + D.shift k - D.tangentAt j x ∧ _
  refine ⟨?_,fun hj => (abs_le.mp (D.small_shift hj)).2.trans u⟩
  unfold cost
  split
  · linarith only [id,t,z,abs_le.mp (D.small_shift hk),D.small.drop 44 20,pow_pos pr 20]
  exact u
theorem jointCost (j : J) {t : ℝ} (ht : |t| ≤ 1/2) : D.Strong j (D.joint t) := by
  let v := -GuardChord.reach r*D.u+t
  have pr := D.small.pos
  have p := pow_pos pr 10
  have w := pow_pos pr 20
  have hv := attachment_range D.small D.lo D.hi ht
  have h := attachment_rise D.small D.sign D.intercept D.slope (D.site_abs j)
    (saddle_bound D.small D.row (D.site_abs j)) (tangent_bound D.small (D.site_abs j))
    (abs_of_pos (pow_pos pr 44)).le hv.1 hv.2
  rw [chord_at] at h
  have main : r^10*GuardChord.reach r/2 + r^44 ≤ D.s*(D.joint t).2 - D.tangentAt j v := by
    unfold tangentAt Strip.h slopeAt joint
    dsimp only [v]
    linarith only [h]
  have b : 1 ≤ GuardChord.reach r := by linarith only [reach_big D.small]
  have nn : 0 ≤ r^10*GuardChord.reach r := mul_nonneg p.le (by linarith)
  have be : r^44 ≤ D.s*(D.joint t).2 - D.tangentAt j v := by linarith only [main,nn]
  refine ⟨?_,fun hj => (abs_le.mp (D.small_shift hj)).2.trans be⟩
  change D.cost j v ≤ _
  unfold cost
  split
  · have u : 1/r ≤ GuardChord.reach r := by
      unfold GuardChord.reach
      exact one_div_le_one_div_of_le (pow_pos pr 40) (by linarith only [D.small.drop 40 1,pr])
    have lo := Pair.abs_prod (abs_of_pos (pow_pos pr 24)).le (D.bands j).1
    have near : |v-D.site j-r^24*(D.band j).lo| ≤ 3*GuardChord.reach r := by
      unfold v
      apply abs_le.mpr
      constructor <;> linarith only [hv.1,hv.2,abs_le.mp lo,D.first j,D.last j,u,b,D.small.drop 24 0]
    have d := (Band.dist_le (pow_pos pr 24) (I:=D.band j) (x:=v-D.site j)
      ⟨le_rfl,(D.band j).ordered⟩).trans near
    have z := mul_le_mul_of_nonneg_right (D.small.drop 20 10)
      (show 0 ≤ GuardChord.reach r by linarith)
    change _ ≤ D.s*(D.joint t).2 - D.tangentAt j v
    linarith only [z,main,mul_le_mul_of_nonneg_left d w.le,nn,pow_pos pr 44]
  exact be

theorem strong (j : J) {P : Point} (a : D.admissible P) : D.Strong j P := by
  rcases a with rfl|rfl|⟨k,hk,x,le,ge,rfl⟩
  · exact D.jointCost j (by norm_num)
  · exact D.jointCost j (by norm_num)
  by_cases h : j = k
  · subst j
    exact D.localCost le ge hk
  exact D.otherCost h le ge hk

theorem onHull (j : J) (hj : j ∈ D.active) (C : D.Cut) (P : Point)
    (h : P ∈ convexHull ℝ (C.G : Set Point)) :
    D.shift j ≤ D.s*P.2 - D.tangentAt j P.1 := by
  let U : Set Point := {p | D.shift j ≤ D.s*p.2 - D.tangentAt j p.1}
  have cc : Convex ℝ U := by
    rintro ⟨x,y⟩ a ⟨z,w⟩ b u v hu hv he
    simp only [U,Set.mem_ofPred_eq,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul,tangentAt] at *
    linarith only [mul_le_mul_of_nonneg_left a hu,mul_le_mul_of_nonneg_left b hv,
      congrArg (fun q => q*(D.shift j + D.h j - D.slopeAt j*D.site j)) he]
  exact convexHull_min (fun p hp => (D.strong j (C.original p hp)).2 hj) cc h

#print axioms strong
#print axioms onHull
end Strip
end FreeNet.Distributed.Twelve
