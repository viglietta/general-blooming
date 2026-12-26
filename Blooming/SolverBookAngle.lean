import SolverBookPrecision

noncomputable section
namespace TriangleTree.Book.Clear
open FreeNet.Distributed.Twelve hiding reach
open SaddleKin SaddleMount SaddleMount.DividerPose
open Attach Backbone Real
open scoped Classical
set_option maxHeartbeats 220000
set_option synthInstance.maxSize 512
variable {a b p q : V} {r θ : ℝ}

def startAngle (a b : V) (t : ℝ) : ℝ :=
  arcsin (span a b * U (sub b a) t)

variable (h : Backbone r a b) {t : ℝ} (g : 0 < t) (m : t ≤ r^140)
include h g m

theorem short_turn : span a b * t ≤ r^90/4 := by
  have pr := h.pos
  have k := mul_le_mul h.short m g.le (by have := reach_pos pr; positivity)
  rw [show 8*reach r*r^140 = 8*r^100 by unfold reach; field_simp] at k
  linarith only [k,h.drop 100 90,mul_pos h.positive g]

theorem chart_ok : 0 < startAngle a b t ∧ startAngle a b t ≤ π/2 ∧
    Fine r (startAngle a b t) ∧ sin (startAngle a b t) = span a b * U (sub b a) t := by
  have v : 0 < span a b * U (sub b a) t :=
    mul_pos h.positive (div_pos (by positivity) (chart_pos _ _))
  have z := mul_le_mul_of_nonneg_left (motion_chart (sub b a) t) h.positive.le
  rw [abs_of_pos g] at z
  have bnd : span a b * U (sub b a) t ≤ r^90 := by
    linarith only [z,short_turn h g m,mul_le_mul_of_nonneg_left
      (le_abs_self (U (sub b a) t)) h.positive.le,v]
  have k : sin (startAngle a b t) = span a b * U (sub b a) t :=
    sin_arcsin (by linarith only [v]) (by linarith only [bnd,h.drop 90 0])
  exact ⟨arcsin_pos.mpr v,arcsin_le_pi_div_two _,
    ⟨by rw [k,abs_of_pos v]; exact bnd,cos_nonneg_of_mem_Icc (arcsin_mem_Icc _)⟩,k⟩

theorem chart_cos : cos (startAngle a b t) = C (sub b a) t := by
  have e : span a b ^ 2 = SaddleKin.sq (sub b a) := Real.sq_sqrt (sq_nn _)
  have f := chart_ok h g m
  have u := sin_sq_add_cos_sq (startAngle a b t)
  rw [f.2.2.2,mul_pow,e] at u
  have v : SaddleKin.sq (sub b a)*t^2 ≤ 1 := by
    rw [← e,← mul_pow]
    exact pow_le_one₀ (mul_nonneg h.positive.le g.le)
      (by linarith only [short_turn h g m,h.drop 90 0])
  have pos : 0 ≤ C (sub b a) t := by
    rw [C,sub_nonneg,B,← mul_div_assoc,div_le_iff₀ (chart_pos _ _)]
    linarith only [v]
  nlinarith only [u,motion_circle (sub b a) t,pos,f.2.2.1.2]

omit h g m in
private theorem matching (d v : V) (s t w : ℝ) (u : s ≠ 0) :
    transform (sm (1/s) d) (s*t) (s^2*w) v = transform d t w v := by
  ext <;> simp only [transform,add,sm,cross] <;> field_simp

theorem chart_move (p : V) :
    (swing a b (startAngle a b t)).move p = turn (sub b a) a t p := by
  simp only [swing,Pivot.move,(chart_ok h g m).2.2.2,chart_cos h g m,C,
    sub_sub_cancel,direction]
  rw [show SaddleKin.sq (sub b a) = span a b ^ 2 from (Real.sq_sqrt (sq_nn _)).symm,
    matching _ _ _ _ _ h.positive.ne']
  rfl

#print axioms chart_ok
#print axioms chart_move
end TriangleTree.Book.Clear
