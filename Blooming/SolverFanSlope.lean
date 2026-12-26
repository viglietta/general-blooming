import SolverFanSigned

noncomputable section
namespace TriangleTree.Blade
open SaddleKin (V)
open SaddleShell (Point)

theorem signed_sq (b : Bool) (p : Point) :
    SaddleKin.sq (signed b p) = Book.Spine.sq p := by
  cases b <;> simp [signed,SaddleKin.sq,SaddleKin.dot,Book.Spine.sq,Book.Spine.ip]
  ring

theorem signed_smul (b : Bool) (p : Point) (a : ℝ) :
    signed b (a • p) = SaddleKin.sm a (signed b p) := by
  cases b <;> ext <;> simp [signed,SaddleKin.sm,Prod.smul_fst,Prod.smul_snd]

theorem signed_sub (b : Bool) (p q : Point) :
    signed b (p-q) = SaddleKin.sub (signed b p) (signed b q) := by
  cases b <;> ext <;> simp [signed,SaddleKin.sub]
  ring

theorem expanding {p q : V} {r s : ℝ}
    (x : SaddleKin.sq p = 1) (y : SaddleKin.sq q = 1)
    (l : 1 ≤ r) (h : 1 ≤ s) :
    SaddleKin.sq (SaddleKin.sub p q) ≤
      SaddleKin.sq (SaddleKin.sub (SaddleKin.sm r p) (SaddleKin.sm s q)) := by
  rw [Rays.scaled,x,y]
  have k := mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le l h)
    (SaddleKin.sq_nn (SaddleKin.sub p q))
  linarith only [k,sq_nonneg (r-s)]

def slope (p : V) := SaddleKin.sm p.y⁻¹ p

theorem length_y {p : V} {t : ℝ} (h : SaddleKin.sq p = t^2) (u : 0 < t) :
    p.y ≤ t := by
  apply le_of_sq_le_sq _ u.le
  simp only [SaddleKin.sq,SaddleKin.dot] at h
  linarith only [h,sq_nonneg p.x,sq_nonneg p.z]

theorem slope_factor {p : V} {r : ℝ} (g : 0 < r) :
    slope p = SaddleKin.sm (r / p.y) (SaddleKin.sm r⁻¹ p) := by
  have h : r / p.y * r⁻¹ = p.y⁻¹ := by
    rw [div_eq_mul_inv,mul_comm r,mul_assoc,mul_inv_cancel₀ g.ne',mul_one]
  ext <;> simp only [slope,SaddleKin.sm,← mul_assoc,h]

theorem contraction {p q : V} {r s : ℝ} (a : SaddleKin.sq p = r^2)
    (b : SaddleKin.sq q = s^2) (x : 0 < r) (y : 0 < s) (u : 0 < p.y) (v : 0 < q.y) :
    SaddleKin.sq (SaddleKin.sub (SaddleKin.sm r⁻¹ p) (SaddleKin.sm s⁻¹ q)) ≤
      SaddleKin.sq (SaddleKin.sub (slope p) (slope q)) := by
  rw [slope_factor (p:=p) x,slope_factor (p:=q) y]
  refine expanding ?_ ?_ ((one_le_div u).mpr (length_y a x)) ((one_le_div v).mpr (length_y b y))
  · rw [Rays.sq_sm,a,← mul_pow,inv_mul_cancel₀ x.ne',one_pow]
  · rw [Rays.sq_sm,b,← mul_pow,inv_mul_cancel₀ y.ne',one_pow]

end TriangleTree.Blade
