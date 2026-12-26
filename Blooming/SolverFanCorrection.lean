import SolverFanDrift
import SolverFanPhase

noncomputable section
namespace TriangleTree.Blade.Joint.Error
open SaddleShell (Point sqDist)
open Book.Spine (ip wedge sq_ge sq_smul square)
open FreeNet.Distributed.Twelve.Hinge (X Y Z Rigid)
set_option maxHeartbeats 360000

open FreeNet (Spin circleMap)
open SaddleKin (V)

variable {g : Point → Point} {δ : ℝ} {d : V}

def corrected (d : V) (g : Point → Point) := FreeNet.extract d 0 (axis (ray g X))
def handed (g : Point → Point) : ℝ := determinant (ray g X) (ray g Y)

theorem vertical (k : FreeNet.Distributed.Twelve.Hinge.Rigid g) (a : Close (tilt g) δ)
    (p : Point) (z : ip p (Z 1) = 0) (one : ip p p = 1) : |(ray g p).2.2| ≤ δ := by
  have l : 0 ≤ Book.Spine.area (tilt g) (ray g p) := sq_ge _
  have m : Book.Spine.sq (ray g p) = 1 := (ray_ip k p p).trans one
  rw [Book.Spine.lagrange,m,mul_one,tilt,ip_sub,ray_ip k,ip_swap (Z 1) p,z,
    zero_sub,neg_sq,ip_swap (Z 1)] at l
  have f (v : Point) : ip v (Z 1) = v.2.2 := by simp [ip]
  rw [f] at l
  exact abs_le_of_sq_le_sq ((sub_nonneg.mp l).trans a.bound) a.nonneg

theorem controlled (k : FreeNet.Distributed.Twelve.Hinge.Rigid g) (a : Close (tilt g) δ) (small : δ ≤ 1/4) :
    0 < radius (ray g X) ∧ handed g ≠ 0 ∧
    (0 < handed g → Close (ray g X - axis (ray g X)) (2*δ) ∧
      Close (ray g Y - quarter (axis (ray g X))) (2*δ)) := by
  have x : ip X X = 1 := by norm_num [ip]
  have y : ip Y Y = 1 := by norm_num [ip]
  exact almost ((ray_ip k X X).trans x) ((ray_ip k Y Y).trans y)
    ((ray_ip k X Y).trans (by norm_num [ip]))
    (vertical k a X (by norm_num [ip]) x) (vertical k a Y (by norm_num [ip]) y) small

theorem valid (p : 0 < SaddleKin.sq d) (h : 0 < radius (ray g X)) :
    FreeNet.Spin.valid d (corrected d g) := by
  let b := corrected d g
  obtain ⟨u,v⟩ := FreeNet.components p 0 (axis (ray g X))
  simp only [Real.cos_zero,Real.sin_zero,mul_zero,mul_one,add_zero,sub_zero] at u v
  have eq : (Real.sqrt (SaddleKin.sq d)*b.1)^2 + (1-SaddleKin.sq d*b.2)^2 = 1 := by
    unfold b corrected
    rw [u,v,add_comm]
    exact axis_unit h
  rw [mul_pow,Real.sq_sqrt p.le] at eq
  change b.1^2 + SaddleKin.sq d*b.2^2 = 2*b.2
  apply mul_left_cancel₀ p.ne'
  linarith only [eq]

theorem exact_start {z : Spin} (p : 0 < SaddleKin.sq d) (v : FreeNet.Spin.valid d z)
    (a : ∀ q, g q = circleMap d z q) : corrected d g = z ∧ handed g = 1 := by
  have eq : (1-SaddleKin.sq d*z.2)^2 + (Real.sqrt (SaddleKin.sq d)*z.1)^2 = 1 := by
    rw [mul_pow,Real.sq_sqrt p.le]
    unfold FreeNet.Spin.valid at v
    linear_combination SaddleKin.sq d * v
  have u : ray g X = (1-SaddleKin.sq d*z.2,Real.sqrt (SaddleKin.sq d)*z.1,0) := by
    simp [ray,a,circleMap,X]
  have w : ray g Y = (-(Real.sqrt (SaddleKin.sq d)*z.1),1-SaddleKin.sq d*z.2,0) := by
    simp [ray,a,circleMap,Y]
  have k : radius (ray g X) = 1 := by simp [radius,u,eq]
  constructor
  · rw [corrected,axis,k,u]
    simp only [FreeNet.extract,div_one,Real.cos_zero,Real.sin_zero,mul_zero,mul_one,
      sub_zero,add_zero,sub_sub_cancel]
    have hz := (Real.sqrt_pos.mpr p).ne'
    ext <;> dsimp <;> field_simp
  · rw [handed,u,w]
    simp only [determinant]
    linarith only [eq]

variable {U : Type} [TopologicalSpace U] (G : U → Point → Point)
    (c : ∀ q, Continuous fun x => G x q)
include c

theorem keep_sign [PreconnectedSpace U] (ne : ∀ x, handed (G x) ≠ 0)
    {s : U} (start : handed (G s) = 1) (x : U) : 0 < handed (G x) := by
  have p : Continuous (fun x => handed (G x)) := by
    unfold handed determinant ray
    fun_prop
  by_contra stop
  have h := le_of_not_gt stop
  obtain ⟨y,yh⟩ := intermediate_value_univ x s p
    (show 0 ∈ Set.Icc (handed (G x)) (handed (G s)) from ⟨h,by rw [start]; norm_num⟩)
  exact ne y yh

theorem corrected_cont (d : V) (h : ∀ x, 0 < radius (ray (G x) X)) :
    Continuous fun x => corrected d (G x) := by
  have t : Continuous (fun x => ray (G x) X) := (c X).sub (c 0)
  have b : Continuous fun x => radius (ray (G x) X) := by
    unfold radius
    fun_prop
  exact (FreeNet.extract_cont d 0).comp ((t.fst.div b (fun x => (h x).ne')).prodMk
    ((t.snd.fst.div b (fun x => (h x).ne')).prodMk (continuous_const (y := (0 : ℝ)))))

#print axioms controlled
#print axioms exact_start
end TriangleTree.Blade.Joint.Error
