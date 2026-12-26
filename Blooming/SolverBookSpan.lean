import SolverBookBackbone

noncomputable section
namespace TriangleTree.Book.Attach
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleMount.AcyclicStress Finset
open scoped Classical
set_option maxHeartbeats 360000
set_option synthInstance.maxSize 512

open SaddleMount
open SaddleKin (V sub sm)
namespace Backbone
variable {r : ℝ} {a b : V}

def span (a b : V) := Real.sqrt (SaddleKin.sq (sub b a))
def direction (a b : V) := sm (1/span a b) (sub b a)
def moment (a b : V) := (direction a b).x*a.y - (direction a b).y*a.x

variable (h : Backbone r a b)
include h

theorem extent :
    |b.x-a.x| ≤ 4*reach r ∧ |b.y-a.y| ≤ 4*reach r ∧ |b.z-a.z| ≤ 4*reach r := by
  have p := reach_pos h.pos
  refine ⟨?_,?_,?_⟩ <;> rw [abs_le] <;> constructor <;>
    linarith only [p,abs_le.mp h.ax,h.ay,abs_le.mp h.az,h.bx,abs_le.mp h.bySide,abs_le.mp h.bz]

theorem positive : 0 < span a b := by
  have w : b.x-a.x < 0 := by
    linarith only [h.bx,abs_le.mp h.ax,reach_pos h.pos]
  apply Real.sqrt_pos.mpr
  simp only [SaddleKin.sq,SaddleKin.dot,sub]
  linarith only [mul_pos_of_neg_of_neg w w,sq_nonneg (b.y-a.y),sq_nonneg (b.z-a.z)]

theorem short : span a b ≤ 8*reach r := by
  have p := reach_pos h.pos
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  have e {x : ℝ} (q : |x| ≤ 4*reach r) : x^2 ≤ (4*reach r)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) q _
  obtain ⟨u,v,w⟩ := h.extent
  simp only [SaddleKin.sq,SaddleKin.dot,sub]
  linarith only [e u,e v,e w,sq_nonneg (reach r)]

theorem unit : SaddleKin.sq (direction a b) = 1 := by
  have p := h.positive
  have g : span a b ^2 = SaddleKin.sq (sub b a) := Real.sq_sqrt (SaddleKin.sq_nn _)
  simp only [direction,sm,SaddleKin.sq,SaddleKin.dot] at g ⊢
  field_simp
  linarith only [g]

theorem large : reach r/100 ≤ moment a b := by
  have p := h.positive
  have e : moment a b = (b.x*a.y-b.y*a.x)/span a b := by
    simp only [moment,direction,sm,sub]
    ring
  have u := reach_pos h.pos
  have k := mul_le_mul_of_nonneg_left h.short u.le
  have s := Pair.abs_prod h.bySide h.ax
  rw [e,le_div_iff₀ p,h.bx,h.ay]
  linarith only [abs_le.mp s,k,sq_nonneg (reach r)]

theorem arm_pos : 0 < moment a b :=
  (div_pos (reach_pos h.pos) (by norm_num : (0:ℝ)<100)).trans_le h.large

end Backbone
#print axioms Backbone.large
end TriangleTree.Book.Attach
