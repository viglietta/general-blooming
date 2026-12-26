import SolverWingMagnitude

noncomputable section
namespace TriangleTree
open SaddleKin
set_option maxHeartbeats 450000

namespace Scale

open SaddleMount.DividerPose
open SaddleKin (V)
variable {r H F : ℝ} {v : V}

theorem accuracy_pos (m : 0 ≤ maxMove H) (l : 0 ≤ rest H) :
    1 ≤ accuracy H := by
  unfold accuracy
  linarith only [m,l]

theorem drift (a : Ribbon r H F v) (s : SaddleMount.Pair.Small r)
    {x y z w : ℝ} (ideal : |x-y| ≤ r^28/100) (extra : |w| ≤ maxMove H*r^27)
    (corr : |z-(x+w)| ≤ (24*maxMove H)*r^54) :
    |z-y| ≤ accuracy H*r^27 := by
  have d := max_nonnegative a
  have e := mul_nonneg a.height.pos (pow_nonneg s.pos.le 27)
  have f := mul_le_mul_of_nonneg_left (s.mono (show 27 ≤ 54 by decide)) d
  unfold accuracy
  apply abs_le.mpr
  constructor <;> linarith only [e,f,abs_le.mp ideal,abs_le.mp extra,abs_le.mp corr,
    s.mono (show 27 ≤ 28 by decide),pow_pos s.pos 27]

theorem rise (a : Ribbon r H F v) (s : SaddleMount.Pair.Small r)
    {x y z w k : ℝ} (ideal : |x-y| ≤ 40*r^51) (extra : |w+k| ≤ rest H*r^46)
    (corr : |z-(x+w)| ≤ (24*maxMove H)*r^54) :
    |z-(y-k)| ≤ accuracy H*r^46 := by
  have d := max_nonnegative a
  have e := mul_nonneg d (pow_nonneg s.pos.le 46)
  have f := mul_le_mul_of_nonneg_left (s.mono (show 46 ≤ 54 by decide)) d
  unfold accuracy
  apply abs_le.mpr
  constructor <;> linarith only [e,f,abs_le.mp ideal,abs_le.mp extra,abs_le.mp corr,
    s.drop 51 46,pow_pos s.pos 51]

#print axioms rise
end Scale
end TriangleTree
