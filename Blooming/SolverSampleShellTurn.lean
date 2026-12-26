import SolverSampleShellBound
import ShellCreaseFrames

noncomputable section
namespace TriangleTree.Book.Jacket
open SaddleShell
open scoped Classical
set_option maxHeartbeats 400000

variable {ι κ : Type*} {L : ι → Side} {K : κ → Side}
  {μ t τ φ D : ℝ} {P Q : Point} {i j : ι} {k : κ} {I H : Side} {b : Bool}

open Real
variable {A : ℝ}

def tiltStep (A t τ : ℝ) :=
  tilt (max A (A+gain A t τ)) (τ*t) - tilt A t

theorem tilt_cont (a : 0 < A) (t : ℝ) : Continuous (tiltStep A t) := by
  have h : ∀ u, max A (A+gain A t u) ≠ 0 :=
    fun _ => (a.trans_le (le_max_left _ _)).ne'
  unfold tiltStep tilt
  exact (Real.continuous_arctan.comp
    ((continuous_id.mul continuous_const).div
      (continuous_const.max (continuous_const.add (continuous_gain _ _))) h)).sub continuous_const

@[simp] theorem tilt_step_start (a : 0 < A) (t : ℝ) : tiltStep A t 1 = 0 := by
  simp [tiltStep,gain_closed a]

theorem polar (a : 0 < A) (t p z : ℝ) :
    (p*A,p*t,z) =
      ((ray 0 0 (tilt A t) (p*spanLen A t)).1,(ray 0 0 (tilt A t) (p*spanLen A t)).2,z) := by
  simp only [ray,zero_add,mul_assoc,(tilt_components a t).1,(tilt_components a t).2]

theorem turn_step (a : 0 < A) (t p z : ℝ) (v : τ ∈ Set.Icc (0:ℝ) 1) :
    turn 0 0 (tiltStep A t τ) (p*A,p*t,z) =
      (p*(A+gain A t τ),p*τ*t,z) := by
  have x := gain_nonneg a t v
  have b := add_pos_of_pos_of_nonneg a x
  have h : spanLen (A+gain A t τ) (τ*t) = spanLen A t := by
    unfold spanLen
    rw [gain_length A t v]

  rw [polar a t p z,turn_ray,tiltStep,max_eq_right (le_add_of_nonneg_right x),
    show tilt A t + (tilt (A + gain A t τ) (τ*t) - tilt A t) = tilt (A + gain A t τ) (τ*t) by ring,mul_assoc p τ,polar b (τ*t) p z,h]

def rotate (I : Side) (t τ : ℝ) (P : Point) :=
  I.bridgeFrame.symm (turn 0 0 (tiltStep I.shift t τ) (I.bridgeFrame P))

theorem rotate_rigid (I : Side) (t τ : ℝ) (P Q : Point) :
    sqDist (rotate I t τ P) (rotate I t τ Q) = sqDist P Q := by
  rw [← I.bridgeFrame_rigid (rotate I t τ P),rotate,rotate,
    Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply,turn_rigid,I.bridgeFrame_rigid]

theorem rotate_pose (m : RimAt L i P) (a : 0 < (L i).shift) (t : ℝ)
    (v : τ ∈ Set.Icc (0:ℝ) 1) :
    rotate (L i) t τ (placed t P) = pose (L i) t τ P := by
  apply (L i).bridgeFrame.injective
  rw [rotate,Homeomorph.apply_symm_apply]
  let z := (L i).a*P.2.1-(L i).b*P.1
  change turn _ _ _ (line (L i) P,P.2.2*t,z) =
    (line (L i) (pose (L i) t τ P),P.2.2*τ*t,_)
  rw [m.own,mul_comm (L i).shift,turn_step a _ _ _ v,m.gain_line]
  exact Prod.ext rfl (Prod.ext rfl (by simp only [z,pose,push]; ring))

#print axioms rotate_pose
#print axioms rotate_rigid
end TriangleTree.Book.Jacket
