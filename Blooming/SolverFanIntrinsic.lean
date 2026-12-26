import SolverFanChain

noncomputable section
namespace TriangleTree.Blade
open Book.Spine (ip square lagrange polar)
open SaddleShell (Point sqDist)

def bond (a b d : ℝ) := (a+b-d)/2

def height (p b x d e f : ℝ) :=
  (Real.sqrt (p*(p*b - (bond p b d)^2)))⁻¹ *
    (bond p b d * bond p x e - p * bond b x f)

theorem axial_formula (a p b x : Point) :
    ip (normalize (transverse (p-a) (b-a))) (x-a) =
      height (sqDist p a) (sqDist b a) (sqDist x a)
        (sqDist p b) (sqDist p x) (sqDist b x) := by
  have line (u v z : Point) :
      ip (transverse u v) z = ip u v * ip u z - Book.Spine.sq u * ip v z := by
    simp [ip,transverse,Prod.smul_fst,Prod.smul_snd]
    ring
  have dot (u v : Point) :
      ip (u-a) (v-a) = bond (sqDist u a) (sqDist v a) (sqDist u v) :=
    polar ⟨v,u,a⟩
  rw [normalize,ip_scale,transverse_norm,lagrange,line,dot,dot,dot,square,square]
  rfl

variable {m : ℕ} {P Q : Pose m}

theorem Pose.final_height (P : Pose m) :
    P.rays.fan.up m = (P.rays.r m)⁻¹ *
      height (sqDist (P.sample 0) P.apex) (sqDist P.pivot P.apex)
        (sqDist (P.sample (Fin.last m)) P.apex)
        (sqDist (P.sample 0) P.pivot)
        (sqDist (P.sample 0) (P.sample (Fin.last m)))
        (sqDist P.pivot (P.sample (Fin.last m))) := by
  change (P.rays.r m)⁻¹ *
    ip (normalize (transverse (P.sample 0 - P.apex) (P.pivot-P.apex)))
      (P.sample (slot m m) - P.apex) = _
  rw [slot_end le_rfl,axial_formula]

theorem Isometric.cost_eq (g : Isometric P Q)
    (x : sqDist (P.sample 0) (P.sample (Fin.last m)) =
      sqDist (Q.sample 0) (Q.sample (Fin.last m)))
    (y : sqDist P.pivot (P.sample (Fin.last m)) =
      sqDist Q.pivot (Q.sample (Fin.last m))) (T δ : ℝ) :
    P.cost T δ = Q.cost T δ := by
  have h : P.rays.fan.up m = Q.rays.fan.up m := by
    rw [Pose.final_height,Pose.final_height,g.toRigid.rays.radius,
      g.radius 0,g.radius (Fin.last m),g.hinge,g.corner,x,y]
  rw [Pose.cost,Pose.cost,g.toRigid.energy,h,Fan.energy,Fan.formula]

#print axioms Isometric.cost_eq
end TriangleTree.Blade
