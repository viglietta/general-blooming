import SolverWingScale

noncomputable section
namespace TriangleTree
open SaddleKin
set_option maxHeartbeats 450000

namespace Scale

structure Regime (r T u H R s E : ℝ) : Prop where
  pos : 0 < r
  small : r ≤ 1
  time : 0 < T
  radius : Bound r 0 2 (R/T)
  span : Bound r 50 H s
  width : Bound r 10 H (T*s)
  energy : Bound r 44 10000 E
  error : Bound r 20 H (u-R/T)

def axial (H : ℝ) := 2*H*H
def normal (H : ℝ) := 4*(axial H)*H + H*10000
def lateral (H : ℝ) := 300*H

variable {r T u H R s E : ℝ}
variable (k : Regime r T u H R s E)
include k

theorem Regime.along : Bound r 60 (axial H) (R*s^2) := by
  have a := (k.radius.mul k.width).mul k.span
  rw [show R/T*(T*s)*s=R*s^2 by have p := k.time; field_simp]
    at a
  exact a

theorem Regime.height :
    Bound r 64 (normal H) (4*R*s^3 + |u-R/T| * E) := by
  have v := Bound.const r (show |(4:ℝ)| ≤ 4 by norm_num)
  have a := (v.mul k.along).mul k.span
  rw [show 4*(R*s^2)*s=4*R*s^3 by ring] at a
  have b : Bound r 20 H |u-R/T| := ⟨k.error.pos,by rw [abs_abs]; exact k.error.size⟩
  exact (a.weaken (j:=64) (by decide) k.pos.le k.small).add (b.mul k.energy)

theorem Regime.side {z : ℝ} (h : 1 ≤ H)
    (d : z^2 ≤ 2*(R/T)^2*(T*s)*E) : Bound r 27 (lateral H) z := by
  have a := Bound.const r (show |(2:ℝ)| ≤ 2 by norm_num)
  have b := ((a.mul (k.radius.mul k.radius)).mul k.width).mul k.energy
  rw [← pow_two (R/T)] at b
  apply b.square (i:=27) d k.pos.le
  · unfold lateral
    linarith only [h]
  unfold lateral
  nlinarith only [h, sq_nonneg (H-1)]

#print axioms Regime.side
end Scale
end TriangleTree
