import StripMeasuredSize
import StripPositiveSocketReady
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

theorem lower (J : SingleCut.Instance m) : 1/2 ≤ weight (datum J) := by
  unfold weight datum
  rw [(supportRaw_eq _).1,radial_spec]
  let r := sourceRadius (wire J)
  have e : SaddleMount.EffectivePlane.len (SaddleMount.Strip.Source.Z r) = r^10*r^10+r^10*r^10+1 := by
    simp [SaddleMount.EffectivePlane.len,SaddleMount.EffectivePlane.inner,SaddleMount.Strip.Source.Z]
  rw [e,←one_div]
  have h : r ≤ 1 := tiny_le_one _
  have p : 0 < r := tiny_pos _
  have q : r^10 ≤ 1 := pow_le_one₀ p.le h
  exact one_div_le_one_div_of_le (by positivity) (Real.sqrt_le_iff.mpr
    ⟨by norm_num,by nlinarith only [q,pow_nonneg p.le 10]⟩)

theorem relation (J : SingleCut.Instance m) (p : Point) :
    let r := sourceRadius (wire J)
    weight (datum J) * SaddleKin.Q (1/r^3) (r^10) (Frame.xyz p) =
      Socket.offset (datum J) - dot (Socket.raw (datum J)) (Frame.xyz p) := by
  intro r
  unfold Socket.offset Socket.raw normal datum
  rw [(supportRaw_eq _).1,(supportRaw_eq _).2,radial_spec]
  simp only [r,SaddleMount.Strip.Source.Z,SaddleKin.point,SaddleKin.Q,dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem level {v : Plane} {p : Point} (a : residual v p = 0) :
    dot (ray v) (Frame.xyz p) = (v.2:ℝ) := by
  rw [Frame.flip]
  exact sub_eq_zero.mp a

#print axioms relation
end Measured
end PairedInteger.Strip.Topology
end
