import SolverSampleSlope

noncomputable section
namespace TriangleTree.FanSample
open SaddleKin Crossing
open scoped Classical
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512

open SaddleMount
variable {r a t u : ℝ} {i j k : ℕ} {p q : Profile}

def wall (b : Bool) : ℝ := if b then -4 else 4

theorem wall_slope (r : ℝ) (j : ℕ) (b : Bool) :
    chord r j (Profile.tilt b) = Book.Attach.tangent r j - wall b * r^20 / 16 := by
  cases b <;> norm_num [chord,Profile.tilt,wall] <;> ring

theorem wall_value (b : Bool) : (Profile.tilt b).height (wall b) = -(1/64) := by
  cases b <;> norm_num [Profile.height,Profile.tilt,wall]

theorem wall_deficit (d : Side) (b : Bool) :
    d.base (point d r i j a (Profile.tilt b) (wall b)).z -
      support r i j (longitudinal r j (wall b)) = -(r^44/64) := by
  rw [excess,wall_value]
  ring

theorem wall_bound (b : Bool) (h : |t| ≤ 4+1/32) :
    |t-wall b|/4 - 1/32 ≤ (Profile.tilt b).height t := by
  suffices u : |t-wall b| ≤ 4*((Profile.tilt b).height t + 1/32) by linarith only [u]
  cases b <;> norm_num [wall,Profile.height,Profile.tilt,abs_le] <;>
    constructor <;> linarith only [abs_le.mp h]

theorem wall_clear (s : Pair.Small r) (d : Side) (b : Bool) (h : |t| ≤ 4+1/32) :
    r^20 * |longitudinal r j t - longitudinal r j (wall b)| / 4 - r^44/32 ≤
      d.base (point d r i j a (Profile.tilt b) t).z -
        support r i j (longitudinal r j t) := by
  rw [excess]
  have e : longitudinal r j t - longitudinal r j (wall b) = r^24*(t-wall b) := by
    unfold longitudinal
    ring
  rw [e,abs_mul,abs_of_pos (pow_pos s.pos 24)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (wall_bound b h) (pow_nonneg s.pos.le 44))
  ring

#print axioms wall_clear
#print axioms wall_deficit

end TriangleTree.FanSample
