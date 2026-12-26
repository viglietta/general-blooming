import SolverBookPivot

noncomputable section
namespace TriangleTree.Book.Attach
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleMount.AcyclicStress Finset
open scoped Classical
set_option maxHeartbeats 360000
set_option synthInstance.maxSize 512

open SaddleMount SaddleMount.DividerPose SaddleKin SupportGuard
open Pair (abs_prod)
variable {r a t s c i j m σ : ℝ}

structure Range (r i j σ : ℝ) : Prop extends DividerPose.Box r i j where
  nonneg : 0 ≤ σ
  small : 2*σ ≤ r^44

structure Pass (r i j σ : ℝ) (H : Pivot) (u : ℝ) : Prop extends
    DividerPose.Valid r i j (8/r) (2*σ) H where
  linear : |H.sn*H.arm i j - σ*u| ≤ 2*σ*r^15

structure Nearby (r i j : ℝ) (p : V) : Prop where
  x : |p.x-i| ≤ 2*r^14
  y : |p.y-j| ≤ 2*r^14
  z : |p.z| ≤ 1

variable {H : Pivot} {u : ℝ} {p : V}

theorem Nearby.loose (h : Nearby r i j p) (b : Pair.Small r) : Loose i j p :=
  ⟨h.x.trans (by linarith only [b.drop 14 0]),
   h.y.trans (by linarith only [b.drop 14 0]),h.z⟩

theorem Pass.arm (h : Pass r i j σ H u) (v : Nearby r i j p) :
    |(H.first p).z - H.arm i j| ≤ 4*r^14 := by
  have a := abs_prod h.direction.x v.y
  have b := abs_prod h.direction.y v.x
  simp only [Pivot.arm,Pivot.first,cross,sub]
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp a,abs_le.mp b]

theorem Pass.travel (h : Pass r i j σ H u) (b : Range r i j σ) (v : Nearby r i j p) :
    |(H.move p).x-p.x| ≤ r^40 ∧ |(H.move p).y-p.y| ≤ r^40 ∧
    |(H.move p).z-p.z| ≤ r^40 ∧ |(H.move p).z-p.z| ≤ (8/r)*(2*σ) := by
  have pr := b.pos
  have q : reserve r (2*σ) / 2 ≤ r^40 := by
    unfold reserve
    have a := mul_le_mul_of_nonneg_left b.small (by positivity : 0 ≤ 64/r^3)
    rw [show 64/r^3*r^44 = 64*r^41 by field_simp] at a
    linarith only [a,b.drop 41 40,pow_pos pr 41]
  obtain ⟨x,y,z⟩ := h.toValid.shift b.toBox (v.loose b.toSmall) b.small
  refine ⟨x.trans q,y.trans q,z.trans ?_,z⟩
  apply (mul_le_mul_of_nonneg_left b.small (by positivity : 0 ≤ 8/r)).trans
  rw [show 8/r*r^44 = 8*r^43 by field_simp]
  linarith only [b.drop 43 40,pow_pos pr 43]

theorem Pass.precise (h : Pass r i j σ H u) (b : Range r i j σ) (v : Nearby r i j p) :
    |(H.move p).z-p.z-σ*u| ≤ σ*r^13 := by
  have pr := b.pos
  have cap : (2*σ)*(16/r^3) ≤ r^14 := by
    apply (mul_le_mul_of_nonneg_right b.small (by positivity : 0 ≤ 16/r^3)).trans
    rw [show r^44*(16/r^3) = 16*r^41 by field_simp]
    linarith only [b.drop 41 14,pow_pos pr 41]
  have z := (h.toValid.arms b.toBox (v.loose b.toSmall)).2.2.2.2
  have e := (quadratic h.circle h.cosine h.sine z).trans
    (mul_le_mul_of_nonneg_left cap ((abs_nonneg _).trans h.sine))
  have a := abs_prod h.sine (h.arm v)
  have d := mul_le_mul_of_nonneg_left (b.drop 14 13) b.nonneg
  have f := mul_le_mul_of_nonneg_left (b.drop 15 13) b.nonneg
  rw [Pivot.z_displacement,delta,abs_le]
  constructor <;> linarith only [abs_le.mp a,abs_le.mp e,abs_le.mp h.linear,d,f,
    mul_nonneg b.nonneg (pow_pos pr 13).le]

#print axioms Pass.travel
#print axioms Pass.precise
end TriangleTree.Book.Attach
