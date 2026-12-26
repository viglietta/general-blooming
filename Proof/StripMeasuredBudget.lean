import StripMeasuredSize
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
theorem estimate {G H s : ℝ} (h : 1 ≤ s) (u : 0 ≤ ε) (v : ε*s^5*4096 ≤ 1)
    (g : G ≤ s) (y : H ≤ s) (w : M ≤ s) (m0 : 0 ≤ M) :
    M+9*H+2*G*(M+ε) ≤ 16*s^2 ∧
    2*G*Align.allowance ε (1/s) (16*s^2) M ≤ 1/s/2 := by
  have hs : 0 < s := by linarith
  have h1 := (fromScale h u v).2.1
  have h2 := le_mul_of_one_le_left hs.le h
  constructor
  · have a := mul_le_mul g (show M+ε ≤ 2*s by linarith) (by positivity) hs.le
    linarith only [a,y,h2,w,hs]
  rw [Align.allowance,div_eq_mul_inv,one_div,inv_inv]
  have a : 4*(16*s^2+M)*(4*ε*s)+ε ≤ 4*(16*s^2+s)*(4*ε*s)+ε := by gcongr
  refine (mul_le_mul (by linarith only [g] : 2*G ≤ 2*s) a (by positivity) (by positivity)).trans ?_
  have l := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (show 4 ≤ 5 by decide)) u
  have t := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (show 2 ≤ 5 by decide)) u
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),←one_div,le_div_iff₀ hs]
  linarith only [v,l,t,show 0 ≤ ε*s^5 by positivity]

attribute [local irreducible] spanBits capacityBits

theorem budget (u : 0 ≤ ε) (v : ε ≤ tiny (errorBits J j))
    (l : 10*box J ≤ M) (w : M ≤ 2^capacityBits J j) :
    Attempts.Budget (build J) (explicit_scale J) (tiny (spanBits J j)) (16*((2:ℝ)^spanBits J j)^2) M ε := by
  have h : (1:ℝ) ≤ 2^spanBits J j := one_le_pow₀ (by norm_num)
  have t : (2:ℝ)^capacityBits J j ≤ 2^spanBits J j :=
    pow_le_pow_right₀ (by norm_num) (guardBits J j).1
  have f : 0 ≤ M := (by unfold box; positivity : 0 ≤ 10*box J).trans l
  obtain ⟨a,b⟩ := estimate h u (scaled (b:=spanBits J j) v) ((groups_le J j).trans t)
    (reachSize J j) (w.trans t) f
  exact ⟨SaddleMount.Strip.Source.room J,tiny_pos _,(fromScale h u (scaled (b:=spanBits J j) v)).1,
    u,f,by positivity,fit J l,a,b.trans (div_le_div_of_nonneg_right (radiusFloor J j 51 (by decide)) (by norm_num))⟩

#print axioms budget
end Measured
end PairedInteger.Strip.Topology
end
