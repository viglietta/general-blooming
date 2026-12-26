import SolverFanSlope
import SolverWingBasis

noncomputable section
namespace TriangleTree.Blade
open SaddleKin (V)
open SaddleShell (Point)

theorem unit_bound {w : V} (h : SaddleKin.sq w = 1) :
    |w.x| ≤ 1 ∧ |w.y| ≤ 1 ∧ |w.z| ≤ 1 := by
  simp only [SaddleKin.sq,SaddleKin.dot] at h
  have g {x : ℝ} (e : x^2 ≤ 1) : |x| ≤ 1 :=
    le_of_sq_le_sq (by rw [sq_abs,one_pow]; exact e) zero_le_one
  refine ⟨g ?_,g ?_,g ?_⟩ <;>
    linarith only [h,sq_nonneg w.x,sq_nonneg w.y,sq_nonneg w.z]

theorem unit_near {x y z : ℝ} (a : 0 ≤ x) (h : x^2+y^2+z^2 = 1) :
    |x-1| ≤ |y| + |z| := by
  have b : x ≤ 1 := le_of_sq_le_sq
    (by linarith only [h,sq_nonneg y,sq_nonneg z]) zero_le_one
  have f (q : ℝ) (k : q^2 ≤ 1) : q^2 ≤ |q| := by
    have v : |q| ≤ 1 := le_of_sq_le_sq (by rw [sq_abs,one_pow]; exact k) zero_le_one
    simpa only [← pow_two,sq_abs] using mul_le_of_le_one_right (abs_nonneg q) v
  have k := f y (by linarith only [h,sq_nonneg x,sq_nonneg z])
  have g := f z (by linarith only [h,sq_nonneg x,sq_nonneg y])
  rw [abs_of_nonpos (sub_nonpos.mpr b)]
  nlinarith only [k,g,h,a,b]

theorem cross_back (e n : Point) : Book.Spine.wedge (Book.Spine.wedge e n) e =
    Book.Spine.sq e • n - Book.Spine.ip e n • e := by
  ext <;> simp [Book.Spine.sq,Book.Spine.ip,Book.Spine.wedge,Prod.smul_fst,Prod.smul_snd] <;> ring

theorem signed_cross (b : Bool) (p q : Point) :
    signed b (Book.Spine.wedge p q) = SaddleKin.cross (signed b p) (signed b q) := by
  cases b <;> ext <;> simp [signed,Book.Spine.wedge,SaddleKin.cross] <;> ring

theorem Frame.signed_n (A : Frame) (b : Bool) :
    signed b A.n = SaddleKin.cross (signed b A.b) (signed b A.e) := by
  rw [← signed_cross,Frame.b,cross_back,A.unit_e,A.orthogonal,zero_smul,sub_zero,one_smul]

end TriangleTree.Blade
