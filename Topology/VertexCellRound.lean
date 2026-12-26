import SurfaceSphere
import Mathlib.Analysis.Real.Sqrt

noncomputable section
namespace SurfaceExact

def UnitSphere : Set R3 := {p | p.1^2 + p.2.1^2 + p.2.2^2 = 1}

namespace Round
open Disk

private def sq (p : R3) := p.1^2 + p.2.1^2 + p.2.2^2

private theorem sq_nonneg' (p : R3) : 0 ≤ sq p := by
  unfold sq
  exact add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)

private theorem positive (p : Sphere) : 0 < √(sq p.val) := by
  apply Real.sqrt_pos_of_pos
  have e := (sphere_height _).mp p.property
  have a : 1 ≤ height p.val := e.ge
  simp only [height,le_max_iff] at a
  unfold sq
  rcases a with h|h|h
  · have k := sq_pos_of_ne_zero (abs_pos.mp (zero_lt_one.trans_le h))
    linarith [sq_nonneg p.val.2.1,sq_nonneg p.val.2.2]
  · have k := sq_pos_of_ne_zero (abs_pos.mp (zero_lt_one.trans_le h))
    linarith [sq_nonneg p.val.1,sq_nonneg p.val.2.2]
  have k := sq_pos_of_ne_zero (abs_pos.mp (zero_lt_one.trans_le h))
  linarith [sq_nonneg p.val.1,sq_nonneg p.val.2.1]

private theorem height_pos (p : UnitSphere) : 0 < height p.val := by
  have e : sq p.val = 1 := p.property
  by_contra! h
  simp only [height,max_le_iff,abs_nonpos_iff] at h
  simp [sq,h.1,h.2.1,h.2.2] at e

private def divPt (p : R3) (a : ℝ) : R3 := (p.1/a,p.2.1/a,p.2.2/a)

private theorem sq_div (p : R3) (a : ℝ) : sq (divPt p a) = sq p / a^2 := by
  simp only [sq,divPt,div_pow,add_div]

private theorem max_div (p : R3) {a : ℝ} (ha : 0 < a) :
    height (divPt p a) = height p / a := by
  simp only [height,divPt,abs_div,abs_of_pos ha,max_div_div_right ha.le]

private theorem twice (p : R3) {a : ℝ} (ha : 0 < a) :
    divPt (divPt p a) (1/a) = p := by
  simp only [divPt,div_div_eq_mul_div,div_one,div_mul_cancel₀ _ ha.ne']

private def outward (p : Sphere) : UnitSphere :=
  ⟨divPt p.val (√(sq p.val)),by
    change sq _ = 1
    rw [sq_div,Real.sq_sqrt (sq_nonneg' _),div_self (Real.sqrt_pos.mp (positive p)).ne']⟩

private def inward (p : UnitSphere) : Sphere :=
  ⟨divPt p.val (height p.val),(sphere_height _).mpr
    ((max_div _ (height_pos p)).trans (div_self (height_pos p).ne'))⟩

private theorem outward_cont : Continuous outward := by
  have nz (p : Sphere) : √(sq p.val) ≠ 0 := (positive p).ne'
  have cs : Continuous (fun p : Sphere => √(sq p.val)) := by unfold sq; fun_prop
  exact ((continuous_subtypeVal.fst.div cs nz).prodMk
    ((continuous_subtypeVal.snd.fst.div cs nz).prodMk
      (continuous_subtypeVal.snd.snd.div cs nz))).subtype_mk _

private theorem bij : Function.Bijective outward := by
  have left : Function.LeftInverse inward outward := by
    intro p
    apply Subtype.ext
    change divPt (divPt p.val (√(sq p.val))) (height (divPt p.val (√(sq p.val)))) = p.val
    rw [max_div _ (positive p),(sphere_height _).mp p.property,twice _ (positive p)]
  have right : Function.RightInverse inward outward := by
    intro p
    apply Subtype.ext
    have e : sq p.val = 1 := p.property
    change divPt (divPt p.val (height p.val)) (√(sq (divPt p.val (height p.val)))) = p.val
    rw [sq_div,Real.sqrt_div (sq_nonneg' _),Real.sqrt_sq (height_pos p).le,e,
      Real.sqrt_one,twice _ (height_pos p)]
  exact ⟨left.injective,right.surjective⟩

def homeomorphism : Sphere ≃ₜ UnitSphere :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective outward bij) outward_cont

end Round

theorem roundSphere {X : Type} [TopologicalSpace X] {W : Set X}
    (e : Nonempty (Metric.sphere (0 : R3) 1 ≃ₜ W)) : Nonempty (UnitSphere ≃ₜ W) :=
  e.map fun h => Round.homeomorphism.symm.trans h

end SurfaceExact
