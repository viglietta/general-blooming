import SolverWingRegime

noncomputable section
namespace TriangleTree
open SaddleKin
set_option maxHeartbeats 450000

namespace Scale

structure Deviation (r H F : ℝ) (v : V) : Prop where
  along : Bound r 60 (axial H) v.x
  side : Bound r 27 (lateral H) v.z
  tilt : Bound r 64 (normal H) (v.y+F)
  loss : Bound r 44 (2*10000) F

variable {r T u H : ℝ} {p q : Rays} {i m : ℕ}

theorem movement (k : Regime r T u H (p.r i) (q.fan.span m) (p.fan.energy T m))
    (h : p.rigid q) (hi : i ≤ m) (small : q.fan.span m ≤ 1)
    (flat : ∀ j, (q.v j).z = 0)
    (order : ∀ j < m, (q.unit j).y ≤ (q.unit (j+1)).y)
    (hu : |u| ≤ 2) (large : 1 ≤ H) :
    Deviation r H (u*p.fan.energy T i) (SaddleKin.sub (p.v i) (q.v i)) := by
  obtain ⟨x,z,y⟩ := Rays.movement h hi small flat order k.time u
  have e := p.fan.energy_mono k.time.le hi
  have b := k.energy.le (show |p.fan.energy T i| ≤ p.fan.energy T m from
    (abs_of_nonneg (p.fan.energy_pos k.time.le i)).trans_le e)
  exact ⟨k.along.le x,k.side large z,k.height.le y,(Bound.const r hu).mul b⟩

structure Axes (r H : ℝ) (e n b : V) : Prop where
  ex : |e.x| ≤ 1
  ey : |e.y| ≤ 1
  ez : |e.z| ≤ 1
  nx : |n.x| ≤ 1
  ny : Bound r 10 H n.y
  nz : Bound r 3 H (n.z-1)
  bx : |b.x| ≤ 1
  bySmall : Bound r 27 H b.y
  bz : Bound r 20 H b.z

def toWorld (e n b v : V) := SaddleKin.add (SaddleKin.add (sm v.x e) (sm v.y n)) (sm v.z b)
def vertical (H : ℝ) := normal H + 2*10000
def cq (H : ℝ) := axial H*1 + vertical H*1 + lateral H*1
def cv (H : ℝ) := axial H*1 + vertical H*H + lateral H*H
def ch (H : ℝ) := axial H*1 + vertical H*H + lateral H*H + normal H

structure Deflection (r H F : ℝ) (v : V) : Prop where
  transverse : Bound r 27 (cq H) v.x
  longitudinal : Bound r 54 (cv H) v.y
  height : Bound r 47 (ch H) (v.z+F)

#print axioms movement
end Scale
end TriangleTree
