import SolverFanOrder

noncomputable section
namespace TriangleTree.Blade
open SaddleShell (Point)
open Book.Spine (ip wedge)

theorem oriented (p w : Point) (a d t u : ℝ) :
    wedge (t • p) (u • (a • p - d • w)) = (t*u*d) • wedge w p := by
  ext <;> simp [wedge,Prod.smul_fst,Prod.smul_snd] <;> ring

variable {m : ℕ}

def Pose.normal (Q : Pose m) := wedge (Q.pivot-Q.apex) (Q.sample 0-Q.apex)

theorem Pose.orientation (Q : Pose m) : ∃ d : ℝ, 0 < d ∧ Q.frame.b = d • Q.normal := by
  let p := Q.sample 0-Q.apex
  let w := Q.pivot-Q.apex
  let t := (Real.sqrt (Book.Spine.sq p))⁻¹
  let u := (Real.sqrt (Book.Spine.sq (transverse p w)))⁻¹
  have h : 0 < t := inv_pos.mpr (Real.sqrt_pos.mpr (Q.nonzero 0))
  have k : 0 < u := inv_pos.mpr
    (Real.sqrt_pos.mpr (positive_transverse (Q.nonzero 0) Q.genuine))
  exact ⟨t*u*Book.Spine.sq p,mul_pos (mul_pos h k) (Q.nonzero 0),
    oriented p w (ip p w) (Book.Spine.sq p) t u⟩

structure Planar (Q : Pose m) : Prop where
  flat : ∀ i, ip Q.normal (Q.sample i-Q.apex) = 0
  oriented : ∀ i : Fin m, 0 ≤ ip Q.normal
    (wedge (Q.sample i.castSucc-Q.apex) (Q.sample i.succ-Q.apex))

theorem Planar.reference {Q : Pose m} (g : Planar Q) (small : Q.rays.fan.span m ≤ 1) :
    Reference Q := by
  obtain ⟨d,p,e⟩ := Q.orientation
  have flat (i : ℕ) : (Q.rays.v i).z = 0 := by
    change ip Q.frame.b (Q.sample (slot m i)-Q.apex) = 0
    rw [e,ip_scale,g.flat,mul_zero]
  refine ⟨flat,rays_order Q.rays small flat ?_⟩
  intro i hi
  let j : Fin m := ⟨i,hi⟩
  change 0 ≤ det2 (Q.frame.read (Q.vector i)) (Q.frame.read (Q.vector (i+1)))
  rw [Frame.read_det,e,ip_scale,Pose.vector,Pose.vector,
    show slot m (i+1) = j.succ from Fin.ext (slot_val hi),
    show slot m i = j.castSucc from Fin.ext (slot_val hi.le)]
  exact mul_nonneg p.le (g.oriented j)

theorem Planar.energy {Q : Pose m} (g : Planar Q) (small : Q.rays.fan.span m ≤ 1)
    {T : ℝ} (p : 0 ≤ T) :
    Q.rays.fan.energy T m ≤ T * (4 * Q.rays.fan.span m ^ 3) := by
  have r := g.reference small
  exact mul_le_mul_of_nonneg_left
    (Q.rays.fan.nominal small (fun i => by simp [Rays.fan,Rays.unit,SaddleKin.sm,r.flat])
      r.order) p

end TriangleTree.Blade
