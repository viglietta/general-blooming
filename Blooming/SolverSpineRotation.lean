import SolverSpineAngle

noncomputable section
namespace TriangleTree.Book.Spine
open SaddleShell (Point)

def liftNormal (e u : Point) := (Real.sqrt (sq e))⁻¹ • wedge e u

theorem wedge_axial (e u : Point) (s r : ℝ) :
    wedge e (s • e + r • u) = r • wedge e u := by
  ext <;> simp [wedge,Prod.smul_fst,Prod.smul_snd] <;> ring

theorem ip_scaled (a b : Point) (s r : ℝ) :
    ip (s • a) (r • b) = (s*r)*ip a b := by
  simp [ip,Prod.smul_fst,Prod.smul_snd]
  ring

theorem side_axis (e u v : Point) (s t r q : ℝ) :
    side e (s • e + r • u) (t • e + q • v) = (r*q)*side e u v := by
  rw [side,wedge_axial,wedge_axial,ip_scaled]
  rfl

theorem turn_axis (e u v : Point) (s t r q : ℝ) :
    turn e (s • e + r • u) (t • e + q • v) = (r*q)*turn e u v := by
  rw [turn,wedge_axial,turn]
  simp [ip,wedge,Prod.smul_fst,Prod.smul_snd]
  ring

theorem side_rot (e u : Point) (c d : ℝ) :
    side e u (c • u + d • liftNormal e u) = c * area e u := by
  rw [liftNormal,smul_smul]
  generalize d * (Real.sqrt (sq e))⁻¹ = t
  simp [side,area,sq,ip,wedge,Prod.smul_fst,Prod.smul_snd]
  ring

theorem turn_rot_raw (e u : Point) (c t : ℝ) :
    turn e u (c • u + t • wedge e u) = t * area e u := by
  simp [turn,area,sq,ip,wedge,Prod.smul_fst,Prod.smul_snd]
  ring

theorem turn_rot (e u : Point) (c d : ℝ) (h : 0 < sq e) :
    turn e u (c • u + d • liftNormal e u) * Real.sqrt (sq e) = d * area e u := by
  rw [liftNormal,smul_smul,turn_rot_raw]
  have p : 0 < Real.sqrt (sq e) := Real.sqrt_pos.mpr h
  field_simp

theorem area_axis (e u : Point) (s r : ℝ) :
    area e (s • e + r • u) = r^2 * area e u := by
  rw [area,wedge_axial,sq_smul]
  rfl

end TriangleTree.Book.Spine
