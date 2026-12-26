import SolverBookSpan
import SolverBookPins
import SolverBookRegular

noncomputable section
namespace TriangleTree.Book.Attach
open FreeNet FreeNet.Distributed FreeNet.Distributed.Twelve
open SaddleMount.AcyclicStress Finset
open scoped Classical
set_option maxHeartbeats 360000
set_option synthInstance.maxSize 512

open SaddleKin (V sub sm)
open SaddleMount SaddleMount.DividerPose
open Pair (abs_prod)
open Backbone
variable {r σ z c : ℝ} {a b p : V}

def spine (a b : V) (σ z c : ℝ) : Pivot :=
  ⟨direction a b,a,σ*z/moment a b,c⟩

structure Opening (a b : V) (σ z c : ℝ) : Prop where
  lower : 0 ≤ z
  upper : z ≤ 1
  circle : (σ*z/moment a b)^2+c^2=1
  cosine : 0 ≤ c

theorem Opening.regular (h : Opening a b σ z c) (u : Backbone r a b) :
    Regular (spine a b σ z c) := ⟨u.unit,h.circle,h.cosine⟩

theorem spine_pins (a b : V) (σ z c : ℝ) :
    (spine a b σ z c).move a = a ∧ (spine a b σ z c).move b = b := by
  constructor <;> apply pivot_pin <;> ext <;>
    simp only [Pivot.first,spine,direction,sm,SaddleKin.cross,sub] <;> ring

theorem spine_moment (u : Backbone r a b) (σ z c : ℝ) :
    (spine a b σ z c).sn * moment a b = σ*z :=
  div_mul_cancel₀ _ u.arm_pos.ne'

theorem Opening.sine (h : Opening a b σ z c) (u : Backbone r a b) (v : 0 ≤ σ) :
    |(spine a b σ z c).sn| ≤ 100*σ*r^40 := by
  have p := u.pos
  have bnd : σ*z ≤ σ := mul_le_of_le_one_right v h.upper
  have e := mul_le_mul_of_nonneg_left u.large (show 0 ≤ 100*σ*r^40 by positivity)
  rw [show 100*σ*r^40*(reach r/100)=σ by unfold reach; field_simp] at e
  change |σ*z/moment a b| ≤ _
  rw [abs_of_nonneg (div_nonneg (mul_nonneg v h.lower) u.arm_pos.le),div_le_iff₀ u.arm_pos]
  exact bnd.trans e

#print axioms spine_pins
#print axioms Opening.sine
end TriangleTree.Book.Attach
