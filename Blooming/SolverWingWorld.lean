import SolverWingBasis

noncomputable section
namespace TriangleTree
open SaddleKin
set_option maxHeartbeats 450000

namespace Scale

variable {r H F : ℝ} {e n b v : V}

theorem Deviation.world (d : Deviation r H F v) (a : Axes r H e n b)
    (p : 0 ≤ r) (s : r ≤ 1) : Deflection r H F (toWorld e n b v) := by
  have y : Bound r 44 (vertical H) v.y := by
    have h := (d.tilt.weaken (j:=44) (by decide) p s).sub d.loss
    rw [add_sub_cancel_right] at h
    exact h
  constructor
  · exact (((d.along.mul (Bound.const r a.ex)).weaken (j:=27) (by decide) p s).add
      ((y.mul (Bound.const r a.nx)).weaken (j:=27) (by decide) p s)).add
      (d.side.mul (Bound.const r a.bx))
  · exact (((d.along.mul (Bound.const r a.ey)).weaken (j:=54) (by decide) p s).add
      (y.mul a.ny)).add (d.side.mul a.bySmall)
  · have h := ((((d.along.mul (Bound.const r a.ez)).weaken (j:=47) (by decide) p s).add
      (y.mul a.nz)).add (d.side.mul a.bz)).add (d.tilt.weaken (j:=47) (by decide) p s)
    rw [show v.x * e.z + v.y * (n.z-1) + v.z * b.z + (v.y+F) =
        (toWorld e n b v).z+F by simp only [toWorld,SaddleKin.add,sm]; ring] at h
    exact h

theorem displacement {T u : ℝ} {i m : ℕ} {P Q : Rays}
    (k : Regime r T u H (P.r i) (Q.fan.span m) (P.fan.energy T m))
    (h : P.rigid Q) (hi : i ≤ m) (small : Q.fan.span m ≤ 1)
    (flat : ∀ j, (Q.v j).z = 0)
    (order : ∀ j < m, (Q.unit j).y ≤ (Q.unit (j+1)).y)
    (hu : |u| ≤ 2) (large : 1 ≤ H) (a : Axes r H e n b) :
    Deflection r H (u*P.fan.energy T i) (toWorld e n b (SaddleKin.sub (P.v i) (Q.v i))) :=
  (movement k h hi small flat order hu large).world a k.pos.le k.small

#print axioms displacement
end Scale
end TriangleTree
