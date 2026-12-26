import SolverSampleNormal

noncomputable section
namespace TriangleTree.FanSample
open SaddleKin Crossing
open scoped Classical
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512

open Book.Spine (ip wedge)

structure Chart (m : ℕ) where
  side : Side
  station : ℝ
  tilt : ℝ
  rise : ℝ
  rate : ℝ
  apex : V
  pivot : V
  sample : Fin (m+1) → V
  apex_plane : side.plane station tilt rise rate apex
  pivot_plane : side.plane station tilt rise rate pivot
  sample_plane : ∀ j, side.plane station tilt rise rate (sample j)
  root : ∀ j, 0 < area side apex pivot (sample j)
  turn : ∀ j k, j < k → 0 < area side apex (sample j) (sample k)

namespace Chart
variable {m : ℕ} (C : Chart m)

def before (x : Fin (m+1)) : V :=
  Fin.cases C.pivot (fun j => C.sample j.castSucc) x

theorem before_zero : C.before 0 = C.pivot := by simp [before]
theorem before_succ (i : Fin m) : C.before i.succ = C.sample i.castSucc := by
  simp [before]

def triangle (j : Fin (m+1)) : Face :=
  ⟨coords C.apex,coords (C.before j),coords (C.sample j)⟩

theorem proper (j : Fin (m+1)) : 0 < Book.Spine.size (C.triangle j) := by
  induction j using Fin.cases with
  | zero =>
    rw [triangle,C.before_zero]
    exact face_proper C.apex_plane C.pivot_plane (C.sample_plane _) (C.root _)
  | succ i =>
    rw [triangle,C.before_succ]
    exact face_proper C.apex_plane (C.sample_plane _) (C.sample_plane _)
      (C.turn _ _ i.castSucc_lt_succ)

def chain : Blade.Chain m where
  face := C.triangle
  fixed _ := rfl
  joined i := congrArg coords (C.before_succ i)
  proper := C.proper

theorem chart_normal : C.chain.pose.normal =
    area C.side C.apex C.pivot (C.sample 0) • normal C.side C.tilt C.rise C.rate := by
  change wedge (coords (C.before 0) - coords C.apex) (coords (C.sample 0) - coords C.apex) = _
  rw [C.before_zero,wedge_normal C.apex_plane C.pivot_plane (C.sample_plane 0)]

theorem flat (i : Fin (m+1)) :
    ip C.chain.pose.normal (coords (C.sample i) - coords C.apex) = 0 := by
  rw [C.chart_normal,Blade.ip_scale,orthogonal C.apex_plane (C.sample_plane i),mul_zero]

theorem forward (i j : Fin (m+1)) (l : i < j) :
    0 < ip C.chain.pose.normal (wedge (coords (C.sample i) - coords C.apex)
      (coords (C.sample j) - coords C.apex)) := by
  rw [C.chart_normal,wedge_normal C.apex_plane (C.sample_plane i) (C.sample_plane j),
    Blade.ip_scale,Blade.ip_swap,Blade.ip_scale]
  exact mul_pos (C.root _) (mul_pos (C.turn i j l) (normal_pos _ _ _ _))

theorem planar : Blade.Planar C.chain.pose :=
  ⟨C.flat,fun i => (C.forward _ _ i.castSucc_lt_succ).le⟩

#print axioms planar
end Chart

end TriangleTree.FanSample
