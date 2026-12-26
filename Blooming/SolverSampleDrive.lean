import SolverSampleContact
import DividerPoseSafe

noncomputable section
namespace TriangleTree.FanSample.Junction
open SaddleKin
open FreeNet.Distributed.Twelve.Front
set_option maxHeartbeats 490000

variable {r t u : ℝ} {d : Side} {A B : FreeNet.Distributed.Twelve.Rail r}

theorem above (h : Sound d A) (s : -(r^10) ≤ 2*t) :
    lowerFlat (axis d A) (rate d A) < t := by
  have p := h.interval (q:= -(r^10)/2) (by
    rw [abs_div,abs_neg,abs_of_pos (pow_pos h.pos 10),abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith)
  exact p.1.trans_le (by linarith only [s])

theorem rate_term (h : Sound d A) (t : ℝ) :
    |rate d A * U (axis d A) t| ≤ 1/10 := by
  have e := SaddleMount.Pair.abs_prod h.rate_bound (motion_bounds h.norm.1 t).1
  linarith only [e,h.drop 10 0]

theorem ratio_limit (h : Sound d A) (t : ℝ) : ratio (axis d A) (rate d A) t ≤ 2 := by
  unfold ratio
  linarith only [(abs_le.mp (motion_bounds h.norm.1 t).2).2,(abs_le.mp (rate_term h t)).2]

private theorem large_cos {a b c : ℝ} (u : a^2 + c*b^2 = 1)
    (v : c ≤ 2) (w : |b| ≤ 1/10) (lo : -(1/10) ≤ a) : 3/5 ≤ a := by
  by_contra! g
  have h : |a| ≤ 3/5 := abs_le.mpr ⟨by linarith only [lo],g.le⟩
  have y := pow_le_pow_left₀ (abs_nonneg _) h 2
  have z := pow_le_pow_left₀ (abs_nonneg _) w 2
  rw [sq_abs] at y z
  linarith only [u,y,z,mul_le_mul_of_nonneg_right v (sq_nonneg b)]

theorem ratio_safe (h : Sound d A) (s : -(r^10) ≤ 2*t) (l : t ≤ flat d A)
    (f : gap d A t ≤ 0) : 1/2 ≤ ratio (axis d A) (rate d A) t := by
  have p := one_pos.trans_le h.norm.1
  have g : 0 ≤ ratio (axis d A) (rate d A) t := by
    rcases l.eq_or_lt with e|e
    · rw [e]; exact (ends_flat p _).ge
    exact (stays_above p (above h s) e).le
  have z : -(r^10) ≤ U (axis d A) t := by
    unfold U
    rw [le_div_iff₀ (chart_pos _ _)]
    linarith only [s,mul_nonneg (pow_pos h.pos 10).le (mul_nonneg (sq_nn (axis d A)) (sq_nonneg t))]
  have x : |U (axis d A) t| ≤ 1/10 := by
    rw [abs_le]
    constructor <;> linarith only [z,f,h.drop 10 0,(abs_le.mp (h.error t)).1]
  have y := abs_le.mp (rate_term h t)
  unfold ratio at g ⊢
  have b := large_cos (motion_circle (axis d A) t) (by linarith only [h.norm.2,h.drop 10 0])
    x (by linarith only [g,y])
  linarith only [b,y]

theorem schedule (h : Sound d A) (k : Sound d B) (s : -(r^10) ≤ 2*t)
    (l : t ≤ flat d A) (phase : 2*|u| ≤ r^10 ∨ t = flat d A) :
    Schedule (r^8) (gap d A t) (gap d B u)
      (ratio (axis d A) (rate d A) t) (ratio (axis d B) (rate d B) u) := by
  obtain ⟨a,b,c⟩ := factor_order (pow_pos h.pos 10).le
    (by linarith only [h.drop 10 0]) h.norm.1 h.norm.2 k.norm.1 h.rate_bound
    (h.error t) (k.error u) s phase
  have e := h.mono (by decide : 8 ≤ 10)
  exact ⟨by linarith only [a,e],b,by linarith only [c,e],ratio_safe h s l,ratio_limit k u⟩

#print axioms schedule
end TriangleTree.FanSample.Junction
