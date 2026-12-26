import SolverFanClipSpokes
import SolverWingBudget

noncomputable section
namespace TriangleTree.FanSample.Clip
open SaddleKin (V coords sub)
open SaddleShell (Point Placement)
open Blade.Joint (Corner Entry CloseShared NearJoint line)
open Blade.Joint.Error (Close)
open Crossing (Faithful transport)
open Book.Attach (trim)
set_option maxHeartbeats 350000
variable {m : ℕ} {C : Chart m} {s : Interval} {z : cyclic C.side C.corners}
    {ι : Type} {a b : ι → Face} {e f : Entry a} {ε r : ℝ}
open Crossing.Budget
open SaddleShell (mix3)
set_option maxRecDepth 4096

theorem trim_left (p q : V) (x : ℝ) :
    coords (trim p q x) - coords p = x • (coords q - coords p) := by
  change mix3 (coords p) (coords q) x - coords p = _
  ext <;> simp [mix3] <;> ring

theorem trim_right (p q : V) (x : ℝ) :
    coords (trim p q x) - coords q = (1-x) • (coords p - coords q) := by
  change mix3 (coords p) (coords q) x - coords q = _
  ext <;> simp [mix3] <;> ring

theorem Moved.of_lengths (s : Interval) (length : ℝ)
    (k : Close (coords C.apex - coords C.pivot) length)
    (h : s.l * length ≤ ε) (w : (1-s.u) * length ≤ ε) :
    Moved ε C s := by
  constructor
  · rw [trim_left]
    exact (k.reverse.scale s.l).widen (by rwa [abs_of_nonneg s.low])
  rw [trim_right]
  exact (k.scale (1-s.u)).widen (by rwa [abs_of_nonneg (sub_nonneg.mpr s.high)])

theorem Moved.of_radius (small : SaddleMount.Pair.Small r)
    (base : Close (coords C.apex) (radius r)) (tip : Close (coords C.pivot) (radius r))
    (lo : s.l ≤ r^142) (hi : 1-s.u ≤ r^142) : Moved (r^100) C s := by
  have p := small.pos
  have k : Close (coords C.apex - coords C.pivot) (arm r) :=
    (base.sub tip).widen (by rw [← two_mul]; exact arm_upper small)
  have w : r^142 * arm r = r^100 := by unfold arm; field_simp
  exact Moved.of_lengths s _ k
    ((mul_le_mul_of_nonneg_right lo k.nonneg).trans w.le)
    ((mul_le_mul_of_nonneg_right hi k.nonneg).trans w.le)

#print axioms Moved.of_radius
end TriangleTree.FanSample.Clip
