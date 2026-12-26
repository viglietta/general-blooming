import SolverFanJointExtract

noncomputable section
namespace TriangleTree.Blade.Joint.Error
open SaddleShell (Point sqDist)
open Book.Spine (ip wedge sq_ge sq_smul square)
open FreeNet.Distributed.Twelve.Hinge (X Y Z Rigid)
set_option maxHeartbeats 360000

abbrev norm2 (p : Point) := Book.Spine.sq p

structure Close (v : Point) (r : ℝ) : Prop where
  nonneg : 0 ≤ r
  bound : norm2 v ≤ r^2

variable {p q : Point} {r s : ℝ}

theorem ip_sub (p q x : Point) : ip (p-q) x = ip p x - ip q x := by
  simp [ip]
  ring

theorem norm_sub (p q : Point) :
    norm2 (p-q) = norm2 p + norm2 q - 2 * ip p q := by
  unfold norm2 Book.Spine.sq
  rw [ip_sub,ip_swap p,ip_swap q,ip_sub,ip_sub,ip_swap q p]
  ring

theorem norm_add (p q : Point) :
    norm2 (p+q) = norm2 p + norm2 q + 2 * ip p q := by
  simp [norm2,Book.Spine.sq,ip]
  ring

theorem norm_coords (p : Point) : norm2 p = p.1^2 + p.2.1^2 + p.2.2^2 := by
  simp only [norm2,Book.Spine.sq,ip,pow_two]

theorem Close.widen (a : Close p r) (h : r ≤ s) : Close p s :=
  ⟨a.nonneg.trans h,a.bound.trans (pow_le_pow_left₀ a.nonneg h _)⟩

theorem Close.coords (a : Close p r) : |p.1| ≤ r ∧ |p.2.1| ≤ r ∧ |p.2.2| ≤ r := by
  have h := a.bound
  rw [norm_coords] at h
  have c {x : ℝ} (u : x^2 ≤ r^2) : |x| ≤ r := abs_le_of_sq_le_sq u a.nonneg
  have x := sq_nonneg p.1
  have y := sq_nonneg p.2.1
  have z := sq_nonneg p.2.2
  exact ⟨c (by linarith),c (by linarith),c (by linarith)⟩

theorem Close.add (a : Close p r) (b : Close q s) : Close (p+q) (r+s) := by
  have l : 0 ≤ Book.Spine.area p q := sq_ge _
  rw [Book.Spine.lagrange] at l
  have g : (ip p q)^2 ≤ norm2 p * norm2 q := sub_nonneg.mp l
  have h : ip p q ≤ r*s := by
    apply le_of_sq_le_sq _ (mul_nonneg a.nonneg b.nonneg)
    rw [mul_pow]
    exact g.trans (mul_le_mul a.bound b.bound (sq_ge _) (sq_nonneg _))
  refine ⟨add_nonneg a.nonneg b.nonneg,?_⟩
  rw [norm_add]
  linarith only [a.bound,b.bound,h]

theorem Close.scale (a : Close p r) (x : ℝ) : Close (x • p) (|x| * r) := by
  refine ⟨mul_nonneg (abs_nonneg _) a.nonneg,?_⟩
  rw [norm2,sq_smul,mul_pow,sq_abs]
  exact mul_le_mul_of_nonneg_left a.bound (sq_nonneg _)

theorem Close.neg (a : Close p r) : Close (-p) r := by
  simpa only [neg_one_smul,abs_neg,abs_one,one_mul] using a.scale (-1)

theorem Close.sub (a : Close p r) (b : Close q s) : Close (p-q) (r+s) := by
  rw [sub_eq_add_neg]
  exact a.add b.neg

theorem Close.of_scaled {x : ℝ} (h : x ≠ 0) (a : Close (x • p) r) :
    Close p (r/|x|) := by
  have w := a.scale x⁻¹
  rw [inv_smul_smul₀ h,abs_inv,inv_mul_eq_div] at w
  exact w

theorem exact_bound (p : Point) : Close p (Real.sqrt (norm2 p)) :=
  ⟨Real.sqrt_nonneg _,(Real.sq_sqrt (sq_ge _)).symm.le⟩

#print axioms Close.add
end TriangleTree.Blade.Joint.Error
