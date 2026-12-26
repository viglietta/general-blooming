import StripPositiveFlight
import StripMeasuredShell

noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Schedule (build)
open SaddleMount.Strip.Source (explicit_scale wire sourceRadius)
open SaddleMount.Strip.Positive
open SaddleMount.EffectivePlane (Plane residual)
open SaddleMount.Strip (world world_front)
open SaddleMount.ExplicitNormal (dot)
open SaddleShell (Point Placement)
open SaddleShell.DividerMotion (Original Initial Joint)
open SaddleKin (V Frame)
open Socket (oldDock oldFrame oldAngle incline stand_unit supportAngle stand_angle
  centerBits center_fit dock_bound hubSide hubPin HingeAt DockAt)
open ShellScale (tiny tiny_pos tiny_anti tiny_le_one)
open scoped Classical
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {m : ℕ} {J : SingleCut.Instance m} {j : ℕ} {ε M : ℝ}
open Measured (errorBits)
open Complexity
open SaddleMount.Strip.Source (normalBits)

def lowerLevel (J : SingleCut.Instance m) := centerBits J + digitsNeeded J
def sufficient (J : SingleCut.Instance m) (l : ℕ) :=
  errorBits J l + shellPlaces J l + capacityBits J l + 1

section
variable {X : Type} {s : X → Word} {n l : X → ℕ} {I : ∀ x, SingleCut.Instance (n x)}

theorem lower_time (a : Start s I) : Tally s (fun x => lowerLevel (I x)) := by
  have h := bits_time a
  have p := h.add (Tally.const s 1)
  have b := (((Tally.const s 100).mul (p.mul p)).add h).add (Tally.const s 1000)
  unfold lowerLevel centerBits ShellScale.Rational.budget ShellScale.Rational.base ShellScale.bits
  exact ((Tally.const s 25000).mul (b.mul p)).add (Tally.length a.file)

theorem sufficient_time (a : Start s I) (p : Tally s l) :
    Tally s (fun x => sufficient (I x) (l x)) :=
  (((Measured.error_time a p).add (shellPlaces_time a p)).add (capacity_time a p)).add (Tally.const s 1)
end

theorem arm_budget {a b j : ℕ} (h : b + a ≤ j) :
    8*((1+(2:ℝ)^a)*tiny (j+11)) ≤ tiny b := by
  have g : 1+(2:ℝ)^a ≤ 2^(a+1) := by
    rw [pow_succ,mul_two]
    exact add_le_add (one_le_pow₀ (by norm_num)) le_rfl
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right g (tiny_pos _).le)
    (by norm_num : (0:ℝ) ≤ 8)).trans ?_
  rw [tiny,tiny,←mul_assoc,←mul_div_assoc,mul_one,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    show (8:ℝ) = 2^3 by norm_num,←pow_add,←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

variable {l : ℕ}

structure Level (J : SingleCut.Instance m) (l j : ℕ) : Prop where
  support : lowerLevel J ≤ l
  accuracy : sufficient J l ≤ j

namespace Level
variable (z : Level J l j)
include z

theorem spare : j ≤ PairedInteger.Strip.accuracy J j ∧
    errorBits J l + capacityBits J l ≤ j ∧ shellPlaces J l ≤ PairedInteger.Strip.accuracy J j := by
  have a := z.accuracy
  unfold sufficient at a
  have b := Socket.allowances J j
  omega

theorem room : Room J j (tiny (errorBits J l)) (2^capacityBits J l) := by
  have a := z.spare
  have h := z.support
  unfold lowerLevel at h
  refine ⟨by unfold capacityBits at a;omega,?_,?_,tiny_le_one _,tiny_anti (by omega),
    arm_budget a.2.1⟩
  · have g : 1 + 2*(2:ℝ)^digitsNeeded J ≤ 2^(digitsNeeded J+2) := by
      rw [pow_add]
      linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=digitsNeeded J)]
    exact g.trans (pow_le_pow_right₀ (by norm_num) (by unfold capacityBits;omega))
  rw [←pow_succ']
  exact pow_le_pow_right₀ (by norm_num) (by unfold capacityBits;omega)

theorem near : Socket.Near (errorBits J l) (datum J) (originPlane J j) := by
  have h := z.spare
  exact (Socket.near J (.inl (build J).D.leftHub) j).1.mono (by unfold normalBits;omega)

#print axioms room
#print axioms lower_time
end Level
end PairedInteger.Strip.Topology
end
