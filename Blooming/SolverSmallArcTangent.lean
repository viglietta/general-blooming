import SolverSmallArcData
import Kinematics

noncomputable section
namespace TriangleTree.SmallTest
open Finset Bridge.Workspace Bridge.Workspace.Triangular.BoxCut
open FiniteDrawing.FiniteZero.Thom
open scoped Classical
set_option maxHeartbeats 200000

namespace SweepTest
open SaddleShell (Point)
variable {J ι : Type}

open SaddleKin (V sq U B chart_pos)

def hinge (d : V) (l h : ℝ) : Window :=
  ⟨sq d,⟨-2*l,1,l*sq d⟩,⟨2*h,-1,-h*sq d⟩,⟨2,0,-sq d⟩⟩

variable {x y l h : ℝ} {d : V}

theorem tangent (d : V) (z : ℝ) : 2 - sq d * B d z = 2 / (1 + sq d*z^2) := by
  unfold B
  have := (chart_pos d z).ne'
  field_simp
  ring

theorem accepts (d : V) {z : ℝ} (a : z ∈ Set.Icc l h) :
    (hinge d l h).allows (U d z) (B d z) := by
  have b : 0 < 2 - sq d * B d z := by rw [tangent]; exact div_pos (by norm_num) (chart_pos d z)
  have c : U d z = z * (2 - sq d * B d z) := by rw [tangent]; unfold U; ring
  refine ⟨by rw [← two_mul]; exact SaddleKin.circle d z,?_⟩
  simp only [hinge,Half.read]
  constructor
  · linarith only [c,mul_le_mul_of_nonneg_right a.1 b.le]
  constructor
  · linarith only [c,mul_le_mul_of_nonneg_right a.2 b.le]
  linarith only [b]

theorem recover (a : (hinge d l h).allows x y) :
    ∃ z ∈ Set.Icc l h, U d z = x ∧ B d z = y := by
  simp only [Window.allows,hinge,Half.read] at a
  let v := 2 - sq d * y
  have p : 0 < v := by dsimp [v]; linarith only [a.2.2.2]
  have e : x^2 = y*v := by dsimp [v]; linarith only [a.1]
  have t : 1 + sq d * (x/v)^2 = 2/v := by
    rw [div_pow,e]
    field_simp
    dsimp [v]; ring
  refine ⟨x/v,⟨(le_div_iff₀ p).mpr ?_, (div_le_iff₀ p).mpr ?_⟩,?_,?_⟩
  · dsimp [v]; linarith only [a.2.1]
  · dsimp [v]; linarith only [a.2.2.1]
  · unfold U
    rw [t]
    field_simp
  unfold B
  rw [t,div_pow,e]
  field_simp

#print axioms accepts
#print axioms recover

end SweepTest
end TriangleTree.SmallTest
