import DividerPoseChain
import DividerSolve

noncomputable section
namespace SaddleMount.DividerPose
open SaddleKin
open DividerSolve (Vec)

def mix (p q v : V) (a : ℝ) := add p (sm a (sub q v))

theorem move_mix (h : Pivot) (p q v : V) (a : ℝ) :
    h.move (mix p q v a) = mix (h.move p) (h.move q) (h.move v) a := by
  ext <;> simp only [Pivot.move,mix,add,sm,sub,transform,cross] <;> ring

theorem path_mix (L : ℕ → Pivot) (n : ℕ) (p q v : V) (a : ℝ) :
    path L n (mix p q v a) = mix (path L n p) (path L n q) (path L n v) a := by
  induction n generalizing p q v with
  | zero => rfl
  | succ n ih => simp only [path,move_mix,ih]

theorem turn_mix (d H p q v : V) (t a : ℝ) :
    turn d H t (mix p q v a) = mix (turn d H t p) (turn d H t q) (turn d H t v) a := by
  have h := move_mix ⟨d,H,U d t,1-B d t⟩ p q v a
  simp only [Pivot.move,sub_sub_cancel] at h
  exact h

def y (r j t : ℝ) (X : Vec) := j + r^24*t + r^28*X 0
def u (r i s : ℝ) (X : Vec) := i + r^24*s + r^28*X 1
def z (r i j t : ℝ) (X : Vec) := level r i j + slope r j*(r^24*t) + r^44*X 2
def w (r i j s : ℝ) (X : Vec) := level r i j - slope r i*(r^24*s) + r^44*X 3

def frontL (r i j A s t : ℝ) (X : Vec) :=
  leftLocal r i A s (y r j t X) (z r i j t X)
def frontR (r i j B s t : ℝ) (X : Vec) :=
  rightLocal r j B t (u r i s X) (w r i j s X)

theorem frontL_mix (r i j A s t : ℝ) (X Y : Vec) (a : ℝ) :
    frontL r i j A s t (X+a • Y) =
      mix (frontL r i j A s t X) (frontL r i j A s t Y) (frontL r i j A s t 0) a := by
  unfold frontL leftLocal
  rw [← turn_mix]
  congr 1
  ext <;> simp [leftRef,y,z,mix,add,sm,sub] <;> ring

theorem frontR_mix (r i j B s t : ℝ) (X Y : Vec) (a : ℝ) :
    frontR r i j B s t (X+a • Y) =
      mix (frontR r i j B s t X) (frontR r i j B s t Y) (frontR r i j B s t 0) a := by
  unfold frontR rightLocal
  rw [← turn_mix]
  congr 1
  ext <;> simp [rightRef,u,w,mix,add,sm,sub] <;> ring

structure Scene where
  r : ℝ
  i : ℝ
  j : ℝ
  A : ℝ
  B : ℝ
  s : ℝ
  t : ℝ
  L : ℕ → Pivot
  R : ℕ → Pivot
  m : ℕ
  n : ℕ

namespace Scene
variable (C : Scene)

def rawL (X : Vec) := frontL C.r C.i C.j C.A C.s C.t X
def rawR (X : Vec) := frontR C.r C.i C.j C.B C.s C.t X
def left (X : Vec) := path C.L C.m (C.rawL X)
def right (X : Vec) := path C.R C.n (C.rawR X)
def target (ξ : ℝ) := goal C.r C.i C.j C.s C.t + ξ

def check (ξ : ℝ) (X : Vec) : Vec :=
  ![((C.left X).y-(C.right X).y)/C.r^28, ((C.right X).x-(C.left X).x)/C.r^28,
    ((C.left X).z-C.target ξ)/C.r^44, ((C.right X).z-C.target ξ)/C.r^44]

theorem check_affine (ξ : ℝ) (X Y : Vec) (a : ℝ) :
    C.check ξ (X+a • Y) = C.check ξ X + a • (C.check ξ Y - C.check ξ 0) := by
  have l : C.left (X+a • Y) = mix (C.left X) (C.left Y) (C.left 0) a := by
    unfold left rawL
    rw [frontL_mix,path_mix]
  have r : C.right (X+a • Y) = mix (C.right X) (C.right Y) (C.right 0) a := by
    unfold right rawR
    rw [frontR_mix,path_mix]
  funext k
  fin_cases k <;> simp [check,l,r,mix,sm,add,sub,div_eq_mul_inv] <;> ring

def residual (ξ : ℝ) : Vec →ᵃ[ℝ] Vec where
  toFun := C.check ξ
  linear := {
    toFun := fun X => C.check ξ X - C.check ξ 0
    map_add' := by
      intro X Y
      have e := C.check_affine ξ X Y 1
      rw [one_smul,one_smul] at e
      rw [e]
      abel
    map_smul' := by
      intro a X
      have e := C.check_affine ξ 0 X a
      rw [zero_add] at e
      simp [e] }
  map_vadd' := by
    intro X Y
    have e := C.check_affine ξ X Y 1
    rw [one_smul,one_smul] at e
    change C.check ξ (Y+X) = (C.check ξ Y - C.check ξ 0) + C.check ξ X
    rw [add_comm Y X,e,add_comm]

theorem zero_means (ξ : ℝ) (X : Vec) (hr : 0 < C.r) (h : C.residual ξ X = 0) :
    C.left X = C.right X ∧ (C.left X).z = C.target ξ := by
  have y₀ : ((C.left X).y-(C.right X).y)/C.r^28 = 0 := congrFun h 0
  have x₀ : ((C.right X).x-(C.left X).x)/C.r^28 = 0 := congrFun h 1
  have l₀ : ((C.left X).z-C.target ξ)/C.r^44 = 0 := congrFun h 2
  have r₀ : ((C.right X).z-C.target ξ)/C.r^44 = 0 := congrFun h 3
  rw [div_eq_iff (pow_pos hr 28).ne',zero_mul,sub_eq_zero] at x₀ y₀
  rw [div_eq_iff (pow_pos hr 44).ne',zero_mul,sub_eq_zero] at l₀ r₀
  exact ⟨V.ext x₀.symm y₀ (l₀.trans r₀.symm),l₀⟩

end Scene
end SaddleMount.DividerPose
