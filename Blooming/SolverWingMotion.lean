import SolverWingRays
import SolverWingDrift

noncomputable section
namespace TriangleTree
open SaddleKin
set_option maxHeartbeats 450000

namespace Rays
variable (p : Rays)
theorem position (i : ℕ) : sm (p.r i) (p.unit i) = p.v i := by
  have h := (p.positive i).ne'
  ext <;> simp [sm,unit,h]

variable {p q : Rays} {i m : ℕ} {T : ℝ}

theorem movement (h : p.rigid q) (hi : i ≤ m) (small : q.fan.span m ≤ 1)
    (flat : ∀ j, (q.v j).z = 0)
    (order : ∀ j < m, (q.unit j).y ≤ (q.unit (j+1)).y)
    (ht : 0 < T) (u : ℝ) :
    |(p.v i).x-(q.v i).x| ≤ p.r i * q.fan.span m ^ 2 ∧
    ((p.v i).z-(q.v i).z)^2 ≤
      2*(p.r i/T)^2 * (T*q.fan.span m) * p.fan.energy T m ∧
    |(p.v i).y-(q.v i).y + u*p.fan.energy T i| ≤
      4*p.r i*q.fan.span m^3 + |u-p.r i/T| * p.fan.energy T m := by
  have sp : p.fan.span m = q.fan.span m := by rw [Fan.span,Fan.span,h.chords]
  have c : Fan.Control p.fan q.fan m :=
    ⟨h.chords,sp.trans_le small,fun j => by simp [fan,unit,sm,flat],order⟩
  have b := c.drift hi (p.positive i).le ht u
  rw [sp] at b
  have x : p.r i * (p.fan.along i - q.fan.along i) = (p.v i).x - (q.v i).x := by
    rw [mul_sub,← p.position i,← q.position i,← h.radius]
    rfl
  have y : p.r i * (p.fan.up i - q.fan.up i) = (p.v i).y - (q.v i).y := by
    rw [mul_sub,← p.position i,← q.position i,← h.radius]
    rfl
  have z : p.r i * (p.fan.side i - q.fan.side i) = (p.v i).z - (q.v i).z := by
    rw [mul_sub,← p.position i,← q.position i,← h.radius]
    rfl
  rw [x,y,z] at b
  exact b

#print axioms movement
end Rays
end TriangleTree
