import SolverFanNearJoint

noncomputable section
namespace TriangleTree.Blade.Joint
open SaddleKin (V coords)
open SaddleShell (Point Placement)
open FreeNet (Spin turnAt)
open Error (Close allowance slope)
set_option maxHeartbeats 340000

variable {ι α : Type} {a b : ι → Face} {D : FiniteDrawing.Data α}
    {rule : SaddleShell.ContactPolicy} {j : ι → α}
    {e f : Entry a} {d o : V} {z : Spin} {W cost : ℝ}

variable {J : Type}

variable {p : Point}

theorem Shared.close (k : Shared b e f p) (eq : e.start.f p = f.start.f p) :
    CloseShared b e f p 0 := by
  obtain ⟨c,t,u,v,y⟩ := k
  refine ⟨c,t,by rw [u]; exact Error.Close.same _,by rw [v]; exact Error.Close.same _,?_,y⟩
  rw [← e.home,← f.home,Corner.placed,Corner.placed,u,v,eq]

theorem Bound.toNear (k : Bound b e f d o z)
    (pos : 0 < SaddleKin.sq d) (valid : FreeNet.Spin.valid d z) (nn : 0 ≤ cost) :
    NearJoint b e f d o z W cost := by
  have along (t : ℝ) : e.start.f (line d o t) = f.start.f (line d o t) := by
    have y := k.origin (SaddleKin.add o (SaddleKin.sm t d))
    rw [spin_fixed] at y
    exact y.symm
  obtain ⟨t,u,ne,l,h⟩ := k.along
  refine ⟨pos,valid,k.origin,⟨t,u,0,ne,l.close (along t),h.close (along u),?_,?_⟩⟩
  · norm_num [Error.slope]
  simpa only [Error.allowance,Error.slope,zero_add,zero_div,mul_zero] using nn

theorem Bound.toStill (k : Bound b e f d o (0,0)) (pos : 0 < SaddleKin.sq d)
    (nn : 0 ≤ cost) : NearJoint b e f d o (0,0) W cost :=
  k.toNear pos (by simp [FreeNet.Spin.valid]) nn

theorem Bound.toRoll {r x : ℝ} (k : Bound b e f d o (FreeNet.Spin.dial d r x))
    (pos : 0 < SaddleKin.sq d) (nn : 0 ≤ cost) :
    NearJoint b e f d o (FreeNet.Spin.dial d r x) W cost :=
  k.toNear pos (FreeNet.Spin.valid_dial d r x) nn

#print axioms Bound.toNear
end TriangleTree.Blade.Joint
