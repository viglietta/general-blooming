import SolverSampleFar
import SolverFanProjected

noncomputable section
namespace TriangleTree.FanSample
open SaddleKin Crossing
open scoped Classical
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 512

open Book.Attach (travel)
variable {m n : ℕ} {C : Chart m} {r I u H : ℝ}

structure Projection (C : Chart m) (n : ℕ) (r I u : ℝ) : Prop where
  rail : Rail r I C.rate
  time : 1 ≤ u ∧ u ≤ 1001/1000
  apex : C.apex = hinge C.side r I C.rate (travel r u)
  tilt : |C.tilt| ≤ 2*r^19
  rise : C.rise = r^10
  samples : ∀ j, Spot C.side r n (C.sample j)

namespace Projection
variable (h : Projection C n r I u)
include h

theorem sight (i : ℕ) : Sight r u (C.chain.pose.ray (rightSide C.side) i) := by
  rw [C.ray,h.apex]
  exact (h.samples _).sight h.rail h.time

theorem inclined (i : ℕ) :
    Inclined r (alpha C.tilt C.rise C.rate) C.tilt (C.chain.pose.ray (rightSide C.side) i) := by
  have g := tilt_limits h.rail h.tilt
  rw [C.ray]
  exact ⟨by rw [h.rise]; exact g.1,g.2,along_axis C.apex_plane (C.sample_plane _)⟩

theorem reach (i : ℕ) :
    Blade.Reach (C.chain.pose.scaled (rightSide C.side) (1/r^40) i) r u 10 :=
  (h.sight i).reach (h.inclined i)

theorem increment (i j : ℕ) :
    let f := C.chain.pose.ray (rightSide C.side)
    |(f j).z / (f j).y - (f i).z / (f i).y| ≤ allowance n*r^50 := by
  have p := h.sight i
  have q := h.sight j
  dsimp only
  rw [C.ray,C.ray]
  rw [C.ray] at p q
  exact (h.samples _).diff h.rail.toSmall (h.samples _) p q

theorem slopes : Blade.Slopes C.chain.pose (rightSide C.side) (allowance n*r^50) := by
  refine ⟨by unfold allowance; positivity,fun i _ => (h.sight i).positive,?_,
    fun i _ => h.increment i (i+1)⟩
  intro i _
  exact ((h.inclined i).width (h.inclined (i+1))
    (h.sight i).positive (h.sight (i+1)).positive).trans (h.increment i (i+1))

theorem projected (big : 210 ≤ H) (small : H*r^20 ≤ 1/2) (count : m * (2*allowance n) ≤ H) :
    Blade.Projected C.chain.pose (rightSide C.side) r u 10 (allowance n) H := by
  have v := mul_le_mul_of_nonneg_left (h.rail.mono (by decide : 20 ≤ 50))
    (show 0 ≤ H by linarith only [big])
  exact ⟨h.rail.pos,by linarith only [h.rail.tiny],
    abs_le.mpr (by constructor <;> linarith only [h.time]),by linarith only [big],
    by linarith only [v,small],by linarith only [h.time,small],
    by linarith only [big],count,fun i _ => h.reach i,h.slopes⟩

#print axioms projected
end Projection

end TriangleTree.FanSample
