import DividerPoseCross

noncomputable section
namespace SaddleMount.DividerPose.Scene
open SaddleKin SupportGuard GuardChord
open DividerSolve (Vec)
set_option maxHeartbeats 420000


def error (r : ℝ) (p q : V) :=
  |p.x-q.x| ≤ r^51 ∧ |p.y-q.y| ≤ r^51 ∧ |p.z-q.z| ≤ r^51

structure Patch (C : Scene) where
  left : Vec → V
  right : Vec → V
  L : ∀ X Y : Vec, ∀ a : ℝ, left (X+a • Y) = mix (left X) (left Y) (left 0) a
  R : ∀ X Y : Vec, ∀ a : ℝ, right (X+a • Y) = mix (right X) (right Y) (right 0) a
  nearL : ∀ X, Inside X → error C.r (left X) (C.left X)
  nearR : ∀ X, Inside X → error C.r (right X) (C.right X)

namespace Patch
variable {C : Scene} (p : Patch C)

def check (ξ : ℝ) (X : Vec) : Vec :=
  ![((p.left X).y-(p.right X).y)/C.r^28, ((p.right X).x-(p.left X).x)/C.r^28,
    ((p.left X).z-C.target ξ)/C.r^44, ((p.right X).z-C.target ξ)/C.r^44]

theorem check_affine (ξ : ℝ) (X Y : Vec) (a : ℝ) :
    p.check ξ (X+a • Y) = p.check ξ X + a • (p.check ξ Y - p.check ξ 0) := by
  have l := p.L X Y a
  have r := p.R X Y a
  funext k
  fin_cases k <;> simp [check,l,r,mix,sm,add,sub,div_eq_mul_inv] <;> ring

def residual (ξ : ℝ) : Vec →ᵃ[ℝ] Vec where
  toFun := p.check ξ
  linear := {
    toFun := fun X => p.check ξ X - p.check ξ 0
    map_add' := by
      intro X Y
      have e := p.check_affine ξ X Y 1
      rw [one_smul,one_smul] at e
      rw [e]
      abel
    map_smul' := by
      intro a X
      have e := p.check_affine ξ 0 X a
      rw [zero_add] at e
      simp [e] }
  map_vadd' := by
    intro X Y
    have e := p.check_affine ξ X Y 1
    rw [one_smul,one_smul] at e
    change p.check ξ (Y+X) = (p.check ξ Y - p.check ξ 0) + p.check ξ X
    rw [add_comm Y X,e,add_comm]

theorem zero_means (ξ : ℝ) (X : Vec) (hr : 0 < C.r) (h : p.residual ξ X = 0) :
    p.left X = p.right X ∧ (p.left X).z = C.target ξ := by
  have y₀ : ((p.left X).y-(p.right X).y)/C.r^28 = 0 := congrFun h 0
  have x₀ : ((p.right X).x-(p.left X).x)/C.r^28 = 0 := congrFun h 1
  have l₀ : ((p.left X).z-C.target ξ)/C.r^44 = 0 := congrFun h 2
  have r₀ : ((p.right X).z-C.target ξ)/C.r^44 = 0 := congrFun h 3
  rw [div_eq_iff (pow_pos hr 28).ne',zero_mul,sub_eq_zero] at x₀ y₀
  rw [div_eq_iff (pow_pos hr 44).ne',zero_mul,sub_eq_zero] at l₀ r₀
  exact ⟨V.ext x₀.symm y₀ (l₀.trans r₀.symm),l₀⟩


end Patch
#print axioms Patch.zero_means
end SaddleMount.DividerPose.Scene
end
