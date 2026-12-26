import SolverWingTolerance
import SolverBookTravel

noncomputable section
namespace TriangleTree.Crossing
open SaddleMount.DividerSolve
set_option maxHeartbeats 500000

open Scale SaddleMount.DividerPose
open Book.Attach (Initial)
open SaddleMount.Pair (abs_prod)
open SaddleKin (V)
variable {r H Z ε i j A B s t u v w x : ℝ} {p : V}

theorem goal_bound (a : Site r i A s) (b : Site r j B t) :
    |goal r i j s t| ≤ 3*r^18 := by
  have h := (abs_of_pos (pow_pos a.pos 24)).le
  have c := abs_prod a.tilt (abs_prod h a.signal)
  have d := abs_prod b.tilt (abs_prod h b.signal)
  unfold goal
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp (a.height b),abs_le.mp c,abs_le.mp d,
    a.drop 43 18,pow_pos a.pos 43]

theorem prepared (a : Site r i A s) (b : Site r j B t) (e : Tolerance r H Z ε)
    (c : Readout r H u v w p)
    (l : |u-(i+r^24*s)| ≤ r^26) (d : |v-(j+r^24*t)| ≤ r^26)
    (h : |w-goal r i j s t| ≤ 60000*r^44) :
    Initial r i j p := by
  have k := (abs_of_pos (pow_pos a.pos 24)).le
  have small : accuracy H*r^27 ≤ r^26 := e.shrink 26
  have high : accuracy H*r^46 ≤ r^45 := e.shrink 45
  constructor
  · apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp c.x,abs_le.mp l,abs_le.mp (abs_prod k a.signal),
      small,a.drop 24 14,a.mono (show 24 ≤ 26 by decide),pow_pos a.pos 24]
  · apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp c.y,abs_le.mp d,abs_le.mp (abs_prod k b.signal),
      small,a.drop 24 14,a.mono (show 24 ≤ 26 by decide),pow_pos a.pos 24]
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp c.z,abs_le.mp h,abs_le.mp (goal_bound a b),
    high,a.drop 18 0,a.drop 44 0,a.drop 45 0]

#print axioms prepared
end TriangleTree.Crossing
