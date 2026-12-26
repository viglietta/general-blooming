import SolverFanPreimage
import SolverFanStation

noncomputable section
namespace TriangleTree.Blade
open SaddleShell (Point Placement sqDist)
variable {m : ℕ}

theorem Pose.up (P : Pose m) (j : ℕ) :
    P.rays.fan.up j = (P.rays.r j)⁻¹ *
      height (sqDist (P.sample 0) P.apex) (sqDist P.pivot P.apex)
        (sqDist (P.sample (slot m j)) P.apex)
        (sqDist (P.sample 0) P.pivot)
        (sqDist (P.sample 0) (P.sample (slot m j)))
        (sqDist P.pivot (P.sample (slot m j))) := by
  change (P.rays.r j)⁻¹ *
    Book.Spine.ip (normalize (transverse (P.sample 0 - P.apex) (P.pivot-P.apex)))
      (P.sample (slot m j) - P.apex) = _
  rw [axial_formula]

theorem Chain.back_signal (C : Chain m) (E : Placement) (T r : ℝ) (i : Fin (m+1)) :
    (C.back E).pose.signal T r i = C.pose.signal T r i := by
  have g := C.back_isometric E
  have h : (C.back E).pose.rays.fan.up i.val = C.pose.rays.fan.up i.val := by
    rw [Pose.up,Pose.up,g.toRigid.rays.radius,g.radius 0,
      g.radius (slot m i.val),g.hinge,g.corner]
    have x : sqDist ((C.back E).pose.sample 0) ((C.back E).pose.sample (slot m i.val)) =
        sqDist (C.pose.sample 0) (C.pose.sample (slot m i.val)) :=
      source_distance E (C.pose.sample 0) (C.pose.sample (slot m i.val))
    have y : sqDist (C.back E).pose.pivot ((C.back E).pose.sample (slot m i.val)) =
        sqDist C.pose.pivot (C.pose.sample (slot m i.val)) :=
      source_distance E C.pose.pivot (C.pose.sample (slot m i.val))
    rw [x,y]
  rw [Pose.signal,Pose.signal,g.toRigid.energy,h,Fan.energy,Fan.formula]

end TriangleTree.Blade
