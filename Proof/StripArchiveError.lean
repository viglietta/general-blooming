import StripArchiveFit
noncomputable section
namespace PairedInteger.Strip.Topology
open FreeNet.Distributed FreeNet.Distributed.Twelve
open FreeNet.Distributed.Twelve.ShellScale.Schedule (build)
open SaddleMount.EffectivePlane (Plane lift err det residual meet lift_len)
open SaddleMount.ExplicitNormal (dot)
open SaddleMount.Strip.Source (rootPlane normalBits carryPlanes)
open SaddleMount.Develop (applyPath)
open SaddleMount.Strip.Positive (sep sep_nonneg triangle)
open Socket (Near RowFit LineFit weight fixed CornerFit movement asV)
open ShellScale (tiny tiny_pos tiny_anti)
open scoped Classical
set_option maxHeartbeats 410000
set_option synthInstance.maxSize 512
set_option maxRecDepth 4096
variable {m l j : ℕ} {J : SingleCut.Instance m}


namespace Planned
variable (f : Planned J l j) (u : Fitted J l j)

theorem sum_error {d a b : ℕ} (h : d+1 ≤ a) (g : d+1 ≤ b)
    {x y z : SaddleMount.EffectivePlane.R} (s : err x y ≤ tiny a ^ 2)
    (t : err y z ≤ tiny b ^ 2) : err x z ≤ tiny d ^ 2 := by
  have r : tiny d = 2*tiny (d+1) := by rw [tiny,tiny,pow_succ];field_simp
  apply (SaddleMount.EffectivePlane.triangle x y z).trans
  rw [r]
  linarith only [s.trans (pow_le_pow_left₀ (tiny_pos _).le (tiny_anti h) 2),
    t.trans (pow_le_pow_left₀ (tiny_pos _).le (tiny_anti g) 2)]

include f in
theorem drift (i : Tile J) (k : Fin (sideCount J i)) :
    err (lift (applyPath (traceAt J j i) (label J i k.val))) (lift (label J i k.val)) ≤
      tiny (j+11)^2 := by
  have h := rim_box f.level.room.digits k
  rw [Socket.within,lift_len] at h
  apply Socket.march_distance
  exact_mod_cast h

include f u in
theorem error (i : Tile J) (k : Fin (sideCount J i)) :
    err (lift (vertexPoint J j i k.val)) (lift (label J i k.val)) ≤ tiny (Measured.errorBits J l)^2 := by
  rw [vertexPoint,folded_eq]
  apply sum_error (a:=cornerBits J l) (b:=j+11) (by unfold cornerBits;omega) ?_
    (f.corner u i k).2.1 (f.drift i k)
  have e := f.level.spare.2.1
  omega

#print axioms error
end Planned
end PairedInteger.Strip.Topology
end
