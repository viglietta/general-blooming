import SolverFanPlacement

noncomputable section
namespace TriangleTree.Blade
open SaddleShell (Point sqDist)
open Book.Spine (ip area wedge square polar)
variable {m : ℕ}

theorem transverse_planar (p w : Point) (t u : ℝ) :
    ip (wedge (t • p) (u • transverse p w)) w = 0 := by
  unfold transverse
  generalize ip p w = r
  generalize Book.Spine.sq p = s
  simp [ip,wedge,Prod.smul_fst,Prod.smul_snd]
  ring

theorem Pose.pivot_flat (P : Pose m) : (P.frame.read (P.pivot-P.apex)).z = 0 :=
  transverse_planar (P.sample 0 - P.apex) (P.pivot-P.apex)
    (Real.sqrt (Book.Spine.sq (P.sample 0 - P.apex)))⁻¹
    (Real.sqrt (Book.Spine.sq (transverse (P.sample 0 - P.apex) (P.pivot-P.apex))))⁻¹

def Pose.rootMetric (P : Pose m) : Face :=
  ⟨P.pivot, P.sample 0, P.apex⟩

theorem Pose.pivot_first (P : Pose m) :
    (P.frame.read (P.pivot-P.apex)).x =
      (Real.sqrt (sqDist (P.sample 0) P.apex))⁻¹ *
      ((sqDist (P.sample 0) P.apex + sqDist P.pivot P.apex -
        sqDist (P.sample 0) P.pivot)/2) := by
  change ip (normalize (P.sample 0 - P.apex)) (P.pivot-P.apex) = _
  rw [normalize,ip_scale,square]
  exact congrArg (_ * ·) (polar P.rootMetric)

structure Isometric (P Q : Pose m) : Prop extends Rigid P Q where
  hinge : sqDist P.pivot P.apex = sqDist Q.pivot Q.apex
  corner : sqDist (P.sample 0) P.pivot = sqDist (Q.sample 0) Q.pivot

variable {P Q : Pose m}

theorem Isometric.pivot (g : Isometric P Q) : P.carry Q Q.pivot = P.pivot := by
  let p := P.frame.read (P.pivot-P.apex)
  let q := Q.frame.read (Q.pivot-Q.apex)
  have x : p.x = q.x := by
    unfold p q
    rw [Pose.pivot_first,Pose.pivot_first,g.hinge,g.corner,g.radius]
  have z : p.z = q.z := P.pivot_flat.trans Q.pivot_flat.symm
  have s : SaddleKin.sq p = SaddleKin.sq q := by
    unfold p q
    rw [Frame.norm,Frame.norm,square,square,g.hinge]
  have y : p.y = q.y := by
    have a : p.y < 0 := P.pivot_side
    have b : q.y < 0 := Q.pivot_side
    rw [SaddleKin.sq,SaddleKin.sq,SaddleKin.dot,SaddleKin.dot,x,z] at s
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (show (p.y-q.y)*(p.y+q.y) = 0 by nlinarith only [s])).resolve_right
      (add_neg a b).ne
  have e : Q.frame.read (Q.pivot-Q.apex) = P.frame.read (P.pivot-P.apex) :=
    (SaddleKin.V.ext x y z).symm
  rw [Pose.carry,e,Frame.recover,add_comm,sub_add_cancel]

end TriangleTree.Blade
