import DividerSpace
import DividerPoseChain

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

def ratio (r a : ℝ) := Real.sqrt (1+a^2+(r^10*(a-1))^2)
def moment (r a t i j : ℝ) := (t-i+a*j)/ratio r a
variable {a i j t m : ℝ}

theorem lower (r a : ℝ) : 1 ≤ ratio r a := by
  have h : 1 ≤ 1+a^2+(r^10*(a-1))^2 := by nlinarith [sq_nonneg a,sq_nonneg (r^10*(a-1))]
  simpa only [Real.sqrt_one,ratio] using Real.sqrt_le_sqrt h

theorem upper (hr : Pair.Small r) (ha : |a| ≤ 3*r^39) :
    ratio r a - 1 ≤ 10*r^20 := by
  have pr := hr.pos
  have small : |a| ≤ r^10 := by linarith only [ha,hr.drop 39 10,pow_pos pr 10]
  have h : |a-1| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp small,hr.drop 10 0]
  have b := abs_prod (abs_of_pos (pow_pos pr 10)).le h
  have v := pow_le_pow_left₀ (abs_nonneg _) b 2
  have w := pow_le_pow_left₀ (abs_nonneg _) small 2
  rw [sq_abs] at v w
  have z : ratio r a ^ 2 = 1+a^2+(r^10*(a-1))^2 := Real.sq_sqrt (by positivity)
  nlinarith only [v,w,z,sq_nonneg (ratio r a - 1),pow_pos pr 20]

theorem deviation (hr : Pair.Small r) (ha : |a| ≤ 3*r^39)
    (hi : |i| ≤ 1/r) (hj : |j| ≤ 1/r) (hm : |m| ≤ 1/r)
    (ht : |t-(m+1/2)| ≤ 1/1000) :
    |moment r a t i j - (m+1/2-i)| ≤ 1/200 := by
  have pr := hr.pos
  have u : |m+1/2-i| ≤ 3/r := by
    have k : 1 ≤ 1/r := (le_div_iff₀ pr).mpr (by linarith [hr.tiny])
    rw [abs_le,show (3:ℝ)/r = 3*(1/r) by ring]
    constructor <;> linarith only [abs_le.mp hi,abs_le.mp hm,k]
  have v := abs_prod (abs_le.mpr
    ⟨by linarith [lower r a,pow_pos pr 20],upper hr ha⟩) u
  rw [show 10*r^20*(3/r)=30*r^19 by field_simp; ring] at v
  have z := abs_prod ha hj
  rw [show 3*r^39*(1/r)=3*r^38 by field_simp] at z
  have hp : 0 < ratio r a := lt_of_lt_of_le zero_lt_one (lower _ _)
  rw [moment,abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith only [abs_le.mp ht,abs_le.mp z,abs_le.mp v,hr.drop 19 0,hr.drop 38 0,
    lower r a]

theorem ends (hr : Pair.Small r) (ha : |a| ≤ 3*r^39)
    (hi : |i| ≤ 1/r) (hj : |j| ≤ 1/r) (hm : |m| ≤ 1/r)
    (ht : |t-(m+1/2)| ≤ 1/1000) :
    (i = m → 49/100 ≤ moment r a t i j) ∧
    (m+1 ≤ i → moment r a t i j ≤ -(49/100)) := by
  have h := abs_le.mp (deviation hr ha hi hj hm ht)
  constructor <;> intro e <;> linarith only [h,e]

#print axioms ends
end Lever
end FreeNet.Distributed.Twelve
