import StripRobustHeight
import SolverSampleShellPlacement

noncomputable section
namespace FreeNet.Distributed.Twelve.Hinge
open SaddleKin SaddleMount SaddleMount.DividerPose DividerTree DividerSpine
open SaddleShell
open scoped Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512

variable {U : Type} [TopologicalSpace U]

theorem sq_sum (x p q v : Point) (a : ℝ) :
    sqDist x (p+a • (q-v)) =
      sqDist x p + a^2*sqDist q v + a*(sqDist x q - sqDist x v - sqDist p q + sqDist p v) := by
  simp [sqDist]
  ring

theorem Rigid.affine {f : Point → Point} (g : Rigid f) (p q v : Point) (a : ℝ) :
    f (p + a • (q-v)) = f p + a • (f q-f v) := by
  apply TriangleTree.Book.Jacket.sq_zero
  rw [sq_sum,g,g,g,g,g,g,← sq_sum]
  simp [sqDist]

namespace Placement

theorem moving (F : Placement U) (p : U → Point) (h : Continuous p) :
    Continuous fun t => F.f t (p t) := by
  let x : Point := (1,0,0)
  let y : Point := (0,1,0)
  let z : Point := (0,0,1)
  have e (t) : F.f t (p t) = F.f t 0 +
      (p t).1 • (F.f t x-F.f t 0) + (p t).2.1 • (F.f t y-F.f t 0) +
      (p t).2.2 • (F.f t z-F.f t 0) := by
    rw [← (F.rigid t).affine,← (F.rigid t).affine,← (F.rigid t).affine]
    congr 1
    ext <;> simp [x,y,z]
  simp_rw [e]
  have hc := F.cont
  fun_prop

def inv (F : Placement U) : Placement U where
  f t := (F.f t).symm
  rigid t := rigid_inv (F.rigid t)
  cont p := F.back _ continuous_const
  back p h := F.moving p h

def join (F G : Placement U) : Placement U where
  f t := (F.f t).trans (G.f t)
  rigid t p q := (G.rigid t _ _).trans (F.rigid t p q)
  cont p := G.moving _ (F.cont p)
  back p h := F.back _ (G.back _ h)

def follow (F : Placement U) (c : Carrier) : Placement U where
  f t := (F.f t).trans c.f
  rigid t p q := (c.isom _ _).trans (F.rigid t p q)
  cont p := c.f.continuous.comp (F.cont p)
  back p h := F.back _ (c.f.symm.continuous.comp h)

def adjust (c : Carrier) (A B G : Placement U) : Placement U :=
  (((place B c).join A.inv).follow ⟨c.f.symm,rigid_inv c.isom⟩).join G

theorem adjust_apply (c : Carrier) (A B G : Placement U) (t : U) (x : Point) :
    (adjust c A B G).f t x =
      G.f t (c.f.symm ((A.f t).symm (B.f t (c.f x)))) := rfl

theorem adjust_fixed (c : Carrier) (A B G : Placement U) {t : U} {x : Point}
    (same : B.f t (c.f x) = A.f t (c.f x)) : (adjust c A B G).f t x = G.f t x := by
  rw [adjust_apply,same,Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply]

end Placement
end FreeNet.Distributed.Twelve.Hinge
end
