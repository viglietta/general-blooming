import StripMeasuredPlane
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
open SaddleMount.EffectivePlane (Plane lift residual inner)
open SaddleMount.Strip.Source (radial radial_spec normalBits)
open SaddleMount.Strip.Source.Station (supportRaw_eq)
open Socket (weight normal ray rootA offset)
open SaddleMount.Strip.Positive (len sep sep_comm small_residual)
open SaddleKin (dot point Q Frame)

theorem depthBound {v : Plane} {p : Point} (a : residual v p = 0)
    (n : Socket.Near k (datum J) v) :
    let r := sourceRadius (wire J)
    weight (datum J) * SaddleKin.Q (1/r^3) (r^10) (Frame.xyz p) ≤
    (1 + Travel.rad p)*tiny k := by
  intro r
  have e := n.offset
  rw [←level a,abs_sub_comm] at e
  rw [relation]
  exact (le_abs_self _).trans (small_residual
    ((sep_comm _ _).trans_le n.ray.2) e le_rfl)

theorem smallProduct {s ε δ M H N : ℝ} (h : 1 ≤ s)
    (e : ε ≤ 1) (d : 0 ≤ δ) (t : 64*s*δ ≤ 1)
    (l : M ≤ s) (u : H ≤ s) (a : N ≤ M+9*H+1+2*(M+ε)) :
    (1+N)*δ ≤ 1/4 := by
  have f : 1 + N ≤ 16*s := by linarith
  linarith only [mul_le_mul_of_nonneg_right f d,t]

attribute [local irreducible] errorBits spanBits capacityBits

theorem landing {v : Plane} {g : Point → ℝ}
    (w : M ≤ 2^capacityBits J j) (d : ε ≤ tiny (errorBits J j))
    (n : Socket.Near (errorBits J j) (datum J) v)
    (z : ∀ p, g p = 0 → residual v p = 0) :
    Attempts.Landing (sourceRadius (wire J)) M ε g := by
  intro p h e
  have a := depthBound (z p e) n
  have h1 : (1:ℝ) ≤ 2^spanBits J j := one_le_pow₀ (by norm_num)
  have t : (2:ℝ)^capacityBits J j ≤ 2^spanBits J j :=
    pow_le_pow_right₀ (by norm_num) (guardBits J j).1
  have u : 64*((2:ℝ)^spanBits J j)*tiny (errorBits J j) ≤ 1 := by
    unfold errorBits
    exact (fromScale h1 (tiny_pos _).le (scaled (b:=spanBits J j) le_rfl)).2.2
  have b := smallProduct h1 (d.trans (tiny_le_one _)) (tiny_pos _).le u
    (w.trans t) (reachSize J j) h
  have f := lower J
  apply le_of_mul_le_mul_left _ (by linarith only [f] : 0 < weight (datum J))
  exact a.trans (b.trans (by linarith only [f]))

#print axioms landing
end Measured
end PairedInteger.Strip.Topology
end
