import StripAttemptAll
import StripTopologyVariable

noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Code FreeNet.Distributed.Twelve.ShellScale.Schedule
open FreeNet.Distributed.Twelve.Hinge
open SaddleMount.Strip.Source (explicit_scale wire sourceBits sourceRadius)
open SaddleShell SaddleShell.DividerMotion
open SaddleMount.Strip.Positive (Setup)
open ShellScale (tiny tiny_pos tiny_anti tiny_le_one)
open scoped Classical
set_option maxHeartbeats 520000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000
variable {m : ℕ} {J : SingleCut.Instance m} {j k : ℕ} {ε M : ℝ}

namespace Measured
open Complexity

def spanBits (J : SingleCut.Instance m) (j : ℕ) :=
  targetBits J j + 142*capacityBits J j + 12*digitsNeeded J + 8

def errorBits (J : SingleCut.Instance m) (j : ℕ) := spanBits J j * 5 + 12

theorem error_time {X : Type} {s : X → Word} {n : X → ℕ}
    {I : ∀ x, SingleCut.Instance (n x)} {j : X → ℕ} (a : Start s I) (p : Tally s j) :
    Tally s (fun x => errorBits (I x) (j x)) := by
  have f := (target_time a p).add ((Tally.const s 142).mul (capacity_time a p))
  have h := (f.add ((Tally.const s 12).mul (Tally.length a.file))).add (Tally.const s 8)
  exact (h.mul (Tally.const s 5)).add (Tally.const s 12)

theorem goal (e : ε ≤ tiny (errorBits J j)) : ε ≤ tiny (targetBits J j) :=
  e.trans (tiny_anti (by unfold errorBits spanBits; omega))

theorem guardBits (J : SingleCut.Instance m) (j : ℕ) :
    capacityBits J j ≤ spanBits J j ∧ 12*digitsNeeded J + 8 ≤ spanBits J j ∧
    142*sourceBits (wire J) ≤ spanBits J j := by
  have : sourceBits (wire J) ≤ capacityBits J j := by unfold capacityBits bits; omega
  unfold spanBits
  omega

theorem radiusFloor (J : SingleCut.Instance m) (j : ℕ) (p : ℕ) (l : p ≤ 142) :
    tiny (spanBits J j) ≤ sourceRadius (wire J)^p := by
  change _ ≤ (1/(2:ℝ)^sourceBits (wire J))^p
  rw [div_pow,one_pow,←pow_mul,mul_comm]
  exact tiny_anti ((Nat.mul_le_mul_right _ l).trans (guardBits J j).2.2)

theorem reachSize (J : SingleCut.Instance m) (j : ℕ) :
    SaddleMount.GuardChord.reach (sourceRadius (wire J)) ≤ 2^spanBits J j := by
  have h := radiusFloor J j 40 (by decide)
  unfold SaddleMount.GuardChord.reach
  exact (one_div_le_one_div_of_le (tiny_pos _) h).trans_eq (by rw [tiny,one_div_one_div])

theorem scaled {b : ℕ} (d : ε ≤ tiny (b*5+12)) :
    ε * ((2:ℝ)^b)^5 * 4096 ≤ 1 := by
  rw [←pow_mul,mul_assoc,←show (2:ℝ)^12 = 4096 by norm_num,←pow_add]
  exact (le_div_iff₀ (by positivity)).mp d

theorem fromScale {s : ℝ} (h : 1 ≤ s) (u : 0 ≤ ε) (v : ε*s^5*4096 ≤ 1) :
    4*ε ≤ 1/s ∧ ε ≤ 1 ∧ 64*s*ε ≤ 1 := by
  have l := mul_le_mul_of_nonneg_left (show s ≤ s^5 by exact le_self_pow₀ h (by decide)) u
  have t := le_mul_of_one_le_right u h
  rw [le_div_iff₀ (show 0 < s by linarith)]
  constructor
  · linarith only [u,l,t,v]
  constructor <;> linarith only [u,l,t,v]

#print axioms error_time
end Measured
end PairedInteger.Strip.Topology
end
