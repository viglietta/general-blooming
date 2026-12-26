import DividerLever
import DividerPoseCross

noncomputable section
namespace FreeNet.Distributed.Twelve
open SaddleMount SaddleMount.GuardChord SaddlePolygon
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

variable {n : ℕ} {I : SingleCut.Instance n} {r : ℝ}

namespace Lever
open SaddleKin SaddleMount.DividerPose
open Pair (abs_prod)

variable {a t m s c i j D w : ℝ}

def pivotL (r a t s c : ℝ) : Pivot :=
  ⟨sm (1/ratio r a) ⟨a,1,r^10*(a-1)⟩,⟨t,0,1/r^3+r^10*t⟩,s,c⟩
def pivotR (r a t s c : ℝ) : Pivot :=
  ⟨sm (1/ratio r a) ⟨1,a,r^10*(1-a)⟩,⟨0,t,1/r^3-r^10*t⟩,s,c⟩

theorem armL (r a t s c i j : ℝ) :
    (pivotL r a t s c).arm i j = moment r a t i j := by
  simp only [pivotL,Pivot.arm,Pivot.first,sm,cross,sub,moment]
  ring
theorem armR (r a t s c i j : ℝ) :
    (pivotR r a t s c).arm i j = -moment r a t j i := by
  simp only [pivotR,Pivot.arm,Pivot.first,sm,cross,sub,moment]
  ring

theorem unit (r a t s c : ℝ) :
    SaddleKin.sq (pivotL r a t s c).d = 1 ∧ SaddleKin.sq (pivotR r a t s c).d = 1 := by
  have v : ratio r a ^ 2 = 1+a^2+(r^10*(a-1))^2 := Real.sq_sqrt (by positivity)
  have d : 0 < ratio r a := by linarith only [lower r a]
  simp only [pivotL,pivotR,sm,SaddleKin.sq,SaddleKin.dot]
  constructor <;> field_simp <;> linarith only [v]

theorem box {d : V} (e : SaddleKin.sq d = 1) : UnitBox d := by
  unfold SaddleKin.sq SaddleKin.dot at e
  constructor <;> rw [abs_le] <;> constructor <;>
    nlinarith [sq_nonneg d.x,sq_nonneg d.y,sq_nonneg d.z]

structure Physical (r D a t m : ℝ) : Prop extends Pair.Small r where
  tilt : |a| ≤ 3*r^39
  index : |m| ≤ 1/r
  close : |t-(m+1/2)| ≤ 1/1000
  room : |m| ≤ D/3
  large : 12 ≤ D

namespace Physical
variable (h : Physical r D a t m)
include h

theorem origin : |t| ≤ 2/r^3 ∧ |1/r^3+r^10*t| ≤ 2/r^3 ∧ |1/r^3-r^10*t| ≤ 2/r^3 := by
  have pr := h.pos
  have z : 1 ≤ 1/r := (le_div_iff₀ pr).mpr (by linarith [h.tiny])
  have sm : |t| ≤ 2/r := by
    rw [abs_le,show (2:ℝ)/r = 2*(1/r) by ring]
    constructor <;> linarith only [abs_le.mp h.close,abs_le.mp h.index,z]
  have q : 1/r ≤ 1/r^3 := one_div_le_one_div_of_le (by positivity)
    (by simpa using h.mono (i:=3) (j:=1) (by decide))
  have f := abs_prod (abs_of_pos (pow_pos pr 10)).le sm
  rw [show r^10*(2/r)=2*r^9 by field_simp] at f
  rw [show (2:ℝ)/r^3 = 2*(1/r^3) by ring]
  refine ⟨by linarith only [sm,q,show (2:ℝ)/r = 2*(1/r) by ring],?_,?_⟩ <;>
    rw [abs_le] <;> constructor <;> linarith only [abs_le.mp f,h.drop 9 0,q,z]

theorem moment_bound (hi : |i| ≤ 1/r) (hj : |j| ≤ 1/r) (space : |i| ≤ D/3) :
    |moment r a t i j| ≤ D-2 := by
  have e := deviation h.toSmall h.tilt hi hj h.index h.close
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp e,abs_le.mp space,abs_le.mp h.room,h.large]

theorem left (hi : |i| ≤ 1/r) (hj : |j| ≤ 1/r) (space : |i| ≤ D/3)
    (circle : s^2+c^2=1) (cos : 0 ≤ c) (sin : |s| ≤ w) :
    DividerPose.Valid r i j D w (pivotL r a t s c) := by
  have pr := h.pos
  refine ⟨box (unit _ _ _ _ _).1,h.origin.1,?_,h.origin.2.1,?_,circle,cos,sin⟩
  · change |(0:ℝ)| ≤ 2/r^3
    rw [abs_zero]; positivity
  · change |(pivotL r a t s c).arm i j| ≤ D-2
    rw [armL]
    exact h.moment_bound hi hj space

theorem right (hi : |i| ≤ 1/r) (hj : |j| ≤ 1/r) (space : |j| ≤ D/3)
    (circle : s^2+c^2=1) (cos : 0 ≤ c) (sin : |s| ≤ w) :
    DividerPose.Valid r i j D w (pivotR r a t s c) := by
  have pr := h.pos
  refine ⟨box (unit _ _ _ _ _).2,?_,h.origin.1,h.origin.2.2,?_,circle,cos,sin⟩
  · change |(0:ℝ)| ≤ 2/r^3
    rw [abs_zero]; positivity
  · change |(pivotR r a t s c).arm i j| ≤ D-2
    rw [armR,abs_neg]
    exact h.moment_bound hj hi space

end Physical
#print axioms Physical.left
#print axioms Physical.right
end Lever
end FreeNet.Distributed.Twelve
