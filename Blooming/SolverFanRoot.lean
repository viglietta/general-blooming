import SolverFanAxes

noncomputable section
namespace TriangleTree.Blade
open SaddleShell (Point)
open Book.Spine

def normalize (p : Point) := (Real.sqrt (Book.Spine.sq p))⁻¹ • p

def transverse (p w : Point) := ip p w • p - Book.Spine.sq p • w

theorem normalized {p : Point} (h : 0 < Book.Spine.sq p) : Book.Spine.sq (normalize p) = 1 := by
  rw [normalize,sq_smul,inv_pow,Real.sq_sqrt h.le,inv_mul_cancel₀ h.ne']

theorem transverse_norm (p w : Point) : Book.Spine.sq (transverse p w) = Book.Spine.sq p * area p w := by
  rw [lagrange]
  simp [transverse,Book.Spine.sq,ip,Prod.smul_fst,Prod.smul_snd]
  ring

theorem transverse_orth (p w : Point) : ip p (transverse p w) = 0 := by
  simp [transverse,Book.Spine.sq,ip,Prod.smul_fst,Prod.smul_snd]
  ring

theorem transverse_sign (p w : Point) : ip (transverse p w) w = -area p w := by
  rw [lagrange]
  simp [transverse,Book.Spine.sq,ip,Prod.smul_fst,Prod.smul_snd]
  ring

variable {p w : Point}

theorem positive_transverse (h : 0 < Book.Spine.sq p) (a : 0 < area p w) :
    0 < Book.Spine.sq (transverse p w) := by rw [transverse_norm]; exact mul_pos h a

def root (h : 0 < Book.Spine.sq p) (a : 0 < area p w) : Frame where
  e := normalize p
  n := normalize (transverse p w)
  unit_e := normalized h
  unit_n := normalized (positive_transverse h a)
  orthogonal := by
    rw [normalize,normalize,ip_scale,ip_swap,ip_scale,ip_swap,transverse_orth]
    ring

theorem read_head (h : 0 < Book.Spine.sq p) (a : 0 < area p w) :
    (root h a).read p = ⟨Real.sqrt (Book.Spine.sq p),0,0⟩ := by
  have e : Real.sqrt (Book.Spine.sq p) • (root h a).e = p :=
    smul_inv_smul₀ (Real.sqrt_pos.mpr h).ne' p
  calc
    _ = (root h a).read (Real.sqrt (Book.Spine.sq p) • (root h a).e) := congrArg _ e.symm
    _ = _ := by rw [Frame.read_scaled,Frame.first]; simp [SaddleKin.sm]

theorem pivot_sign (h : 0 < Book.Spine.sq p) (a : 0 < area p w) :
    ((root h a).read w).y < 0 := by
  change ip (normalize (transverse p w)) w < 0
  rw [normalize,ip_scale,transverse_sign]
  exact mul_neg_of_pos_of_neg
    (inv_pos.mpr (Real.sqrt_pos.mpr (positive_transverse h a))) (neg_neg_of_pos a)

end TriangleTree.Blade
