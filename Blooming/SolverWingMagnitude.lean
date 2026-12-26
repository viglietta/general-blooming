import SolverWingBlend
import SolverWingRotated

noncomputable section
namespace TriangleTree
open SaddleKin
set_option maxHeartbeats 450000

namespace Scale

open SaddleKin SaddleMount.DividerPose

def maxMove (H : ℝ) := max (max (twice (cq H)) (twice (cv H))) (rest H + 20000)

theorem Ribbon.max {r H F : ℝ} {v : V}
    (a : Ribbon r H F v) (s : SaddleMount.Pair.Small r)
    (p : 0 ≤ F) (q : F ≤ 20000*r^44) :
    Capped (maxMove H*r^27) v := by
  have h : r ≤ 1 := by linarith only [s.tiny]
  have u := (a.height.weaken (j:=44) (by decide) s.pos.le h).sub
    (Bound.of_pos (by norm_num) p q)
  rw [add_sub_cancel_right] at u
  have k := (a.longitudinal.weaken (j:=27) (by decide) s.pos.le h).size
  have l := (u.weaken (j:=27) (by decide) s.pos.le h).size
  have f := pow_nonneg s.pos.le 27
  unfold maxMove
  exact ⟨a.transverse.size.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) f),
    k.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) f),
    l.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) f)⟩

theorem Capped.flip {m : ℝ} {v : V} (a : Capped m v) :
    Capped m ⟨v.y,v.x,-v.z⟩ :=
  ⟨a.y,a.x,by simpa only [abs_neg] using a.z⟩

def accuracy (H : ℝ) := 1 + maxMove H + 24*maxMove H + rest H

theorem max_nonnegative {r H F : ℝ} {v : V} (a : Ribbon r H F v) :
    0 ≤ maxMove H :=
  le_trans a.transverse.pos ((le_max_left _ _).trans (le_max_left _ _))

#print axioms Ribbon.max
end Scale
end TriangleTree
